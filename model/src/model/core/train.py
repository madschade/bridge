"""Training learners by playing deals at their tables.

Each round:

1. draws `deals` training deals, and for each a table, in proportion to the
   tables' weights, with North-South and East-West exchanged half the time;
2. bids them, every learner drawing its calls from its policy;
3. scores each contract from the deal's tricks: each side's reward is its
   IMPs against the deal's par score, or against the most it can score in a
   contract of its own;
4. grades each learner call by how much better the side did than the critic
   expected, and moves the policy towards the calls that did better (PPO), and
   the critic towards the rewards that happened.

Every `save_every` rounds a copy of each learner's weights is saved, and every
`eval_every` rounds each table is measured on held-out deals, each model
taking its likeliest call.
"""

from __future__ import annotations

import json
from collections.abc import Callable, Sequence
from dataclasses import asdict, dataclass, fields
from pathlib import Path

import numpy as np
import torch
from torch import nn

from bridgesim.core.hand import Bidding
from bridgesim.core.library import Library
from bridgetypes.seats import Side
from deals.core.corpus import Board, Corpus
from deals.core.par import best_score, par_score
from score.duplicate import imps

from .bidding import RUNS, LearnerCalls, Models, bid_boards, frozen_path
from .config import RunConfig
from .measure import result
from .nets import Critic, CriticInputs, PlayerInputs, Policy
from .seats import Table

#: Rewards are IMPs; the critic predicts them divided by this.
REWARD_SCALE = 10.0


@dataclass
class Learner:
    name: str
    policy: Policy
    critic: Critic
    policy_opt: torch.optim.Optimizer
    critic_opt: torch.optim.Optimizer


@dataclass(frozen=True, slots=True)
class Update:
    """One learner's round."""

    calls: int
    #: The mean reward of its calls, in IMPs against the run's `reward`.
    reward: float
    policy_loss: float
    critic_loss: float
    #: How open the policy's choices are: 0 when it always makes one call.
    entropy: float


@dataclass(frozen=True, slots=True)
class TableScore:
    """A table measured on held-out deals, played both ways round."""

    table: str
    boards: int
    #: The IMPs against par a board of the pair sitting North-South as the
    #: table is written, and of the other pair.
    first_pair: float
    second_pair: float
    #: IMPs from par a board, whichever side the difference favours.
    from_par: float

    def text(self) -> str:
        return (
            f"  {self.table}\n"
            f"    N-S pair {self.first_pair:+.2f}, E-W pair {self.second_pair:+.2f} IMPs a board"
            f" against par; {self.from_par:.2f} from par"
        )


@dataclass(frozen=True, slots=True)
class RoundLog:
    """A line of the run's `log.jsonl`."""

    round: int
    learners: dict[str, Update]
    #: The share of the round's deals passed out.
    passed_out: float
    #: Each table measured on held-out deals, in rounds that measure them.
    held_out: list[TableScore] | None


@dataclass(frozen=True, slots=True)
class Deals:
    """Boards, with in the same order their par scores, North-South's, and the
    most each side can score in a contract of its own."""

    boards: list[Board]
    par: np.ndarray
    best_ns: np.ndarray
    best_ew: np.ndarray


def _boards(corpus: Corpus, seed: int, first: int, last: int) -> Deals:
    boards = [b for b in corpus.boards(seed) if first <= b.board <= last]
    if not boards:
        raise ValueError(f"the corpus holds no boards {first} to {last} of seed {seed}")
    return Deals(
        boards,
        np.array([par_score(b) for b in boards]),
        np.array([best_score(b, Side.NS) for b in boards]),
        np.array([best_score(b, Side.EW) for b in boards]),
    )


def _rewards(
    deals: Deals, picks: np.ndarray, biddings: Sequence[Bidding], reward: str
) -> tuple[np.ndarray, np.ndarray]:
    """Each deal's reward for North-South and for East-West, in IMPs."""
    ns, ew = [], []
    for i, bidding in zip(picks, biddings, strict=True):
        par = int(deals.par[i])
        score = result(deals.boards[i], bidding, par).score
        if reward == "par":
            ns.append(imps(score - par))
            ew.append(-ns[-1])
        else:
            ns.append(imps(score - int(deals.best_ns[i])))
            ew.append(imps(-score - int(deals.best_ew[i])))
    return np.array(ns), np.array(ew)


def train(
    config: RunConfig,
    config_text: str,
    library: Library,
    resume: bool = False,
    say: Callable[[str], None] = print,
    runs: Path = RUNS,
) -> Path:
    """Train the config's learners, writing to the run's folder under `runs`;
    returns the folder."""
    cfg = config.training
    run = runs / config.name
    if (run / "log.jsonl").exists() and not resume:
        raise FileExistsError(f"{run} holds a run already; resume it, or name the run differently")
    run.mkdir(parents=True, exist_ok=True)
    (run / "config.toml").write_text(config_text)

    with Corpus(config.data.corpus) as corpus:
        training = _boards(corpus, config.data.seed, *config.data.train)
        holdout = _boards(corpus, config.data.seed, *config.data.holdout)
    say(f"{len(training.boards)} training deals, {len(holdout.boards)} held out")

    torch.manual_seed(cfg.seed)
    learners = {}
    for name in config.learners:
        policy, critic = Policy(config.systems, cfg.hidden), Critic(cfg.hidden)
        if name in config.start and not resume:
            # The weights for systems known by name follow the order of the
            # systems each run names, so they carry over only between runs
            # naming the same systems.
            path = frozen_path(config.start[name], runs)
            if not path.is_file():
                raise FileNotFoundError(f"learner {name} starts from {path}, which does not exist")
            policy.load_state_dict(Policy.load(path).state_dict())
            say(f"learner {name} starts from {config.start[name]}")
        learners[name] = Learner(
            name,
            policy,
            critic,
            torch.optim.Adam(policy.parameters(), lr=cfg.lr),
            torch.optim.Adam(critic.parameters(), lr=cfg.lr),
        )
    start = 1
    if resume:
        start = _restore(run, learners) + 1
        say(f"resuming at round {start}")
    models = Models(library, {n: lr.policy for n, lr in learners.items()}, runs)
    rng = np.random.default_rng(cfg.seed + start)
    generator = torch.Generator().manual_seed(cfg.seed + start)

    with (run / "log.jsonl").open("a") as log:
        for round_ in range(start, cfg.rounds + 1):
            tables = _playable(config.tables, runs)
            weights = np.array([t.weight for t in tables])
            picks = rng.choice(len(training.boards), cfg.deals)
            boards = [training.boards[i] for i in picks]
            dealt = [
                tables[t].swapped() if swap else tables[t]
                for t, swap in zip(
                    rng.choice(len(tables), cfg.deals, p=weights / weights.sum()),
                    rng.random(cfg.deals) < 0.5,
                    strict=True,
                )
            ]
            for lr in learners.values():
                lr.policy.eval()
            biddings, kept = bid_boards(boards, dealt, models, generator=generator)
            ns_rewards, ew_rewards = _rewards(training, picks, biddings, cfg.reward)
            updates = {
                n: _update(learners[n], calls, ns_rewards, ew_rewards, config)
                for n, calls in kept.items()
            }
            passed_out = sum(b.contract is None for b in biddings) / len(biddings)
            held_out = None
            if round_ % 10 == 0 or round_ == start:
                say(
                    f"round {round_}: {passed_out:.0%} passed out; "
                    + "; ".join(
                        f"{n} {u.reward:+.2f} IMPs against {cfg.reward}, entropy {u.entropy:.2f}"
                        for n, u in updates.items()
                    )
                )
            if round_ % cfg.save_every == 0 or round_ == cfg.rounds:
                for lr in learners.values():
                    _save(run, lr, round_)
            if round_ % cfg.eval_every == 0 or round_ == cfg.rounds:
                scores = evaluate(config.tables, models, holdout, cfg.eval_deals)
                say(f"round {round_}, held-out deals:\n" + "\n".join(s.text() for s in scores))
                held_out = scores
            log.write(json.dumps(asdict(RoundLog(round_, updates, passed_out, held_out))) + "\n")
            log.flush()
    return run


def _playable(tables: Sequence[Table], runs: Path) -> list[Table]:
    """The tables whose frozen seats' weights exist: a table that plays this
    run's own later copy joins once that copy is saved."""
    ready = [
        t
        for t in tables
        if all(s.kind != "frozen" or frozen_path(s.name, runs).is_file() for s in t.callers)
    ]
    if not ready:
        raise FileNotFoundError("every table has a frozen seat whose weights do not exist")
    return ready


def _rows[T](x: T, idx: np.ndarray) -> T:
    return type(x)(*(getattr(x, f.name)[idx] for f in fields(x)))  # type: ignore[arg-type]


def _concat[T](parts: list[T]) -> T:
    return type(parts[0])(  # type: ignore[call-arg]
        *(np.concatenate([getattr(p, f.name) for p in parts]) for f in fields(parts[0]))  # type: ignore[arg-type]
    )


def _update(
    lr: Learner,
    calls: LearnerCalls,
    ns_rewards: np.ndarray,
    ew_rewards: np.ndarray,
    config: RunConfig,
) -> Update:
    """One PPO update of a learner from its calls in a round."""
    cfg = config.training
    players: PlayerInputs = _concat(calls.players)
    critics: CriticInputs = _concat(calls.critics)
    actions = torch.from_numpy(np.concatenate(calls.actions)).long()
    old_logp = torch.from_numpy(np.concatenate(calls.logps)).float()
    deals = np.concatenate(calls.deals)
    north_south = np.concatenate(calls.north_south)
    reward_imps = np.where(north_south, ns_rewards[deals], ew_rewards[deals])
    reward = torch.from_numpy(reward_imps / REWARD_SCALE).float()
    lr.policy.train()
    lr.critic.train()
    with torch.no_grad():
        advantage = reward - lr.critic(critics)
    advantage = (advantage - advantage.mean()) / (advantage.std() + 1e-8)

    n = len(actions)
    totals = np.zeros(3)
    batches = 0
    for _ in range(cfg.epochs):
        for idx in np.array_split(np.random.permutation(n), max(1, n // cfg.minibatch)):
            t = torch.from_numpy(idx)
            logp_all = torch.log_softmax(lr.policy(_rows(players, idx)), dim=-1)
            logp = logp_all.gather(1, actions[t][:, None])[:, 0]
            ratio = (logp - old_logp[t]).exp()
            a = advantage[t]
            policy_loss = -torch.min(ratio * a, ratio.clamp(1 - cfg.clip, 1 + cfg.clip) * a).mean()
            entropy = -(logp_all.exp() * logp_all).sum(-1).mean()
            loss = policy_loss - cfg.entropy * entropy
            lr.policy_opt.zero_grad()
            loss.backward()
            nn.utils.clip_grad_norm_(lr.policy.parameters(), 1.0)
            lr.policy_opt.step()

            critic_loss = nn.functional.mse_loss(lr.critic(_rows(critics, idx)), reward[t])
            lr.critic_opt.zero_grad()
            critic_loss.backward()
            nn.utils.clip_grad_norm_(lr.critic.parameters(), 1.0)
            lr.critic_opt.step()
            totals += [policy_loss.item(), critic_loss.item(), entropy.item()]
            batches += 1
    lr.policy.eval()
    lr.critic.eval()
    p, c, e = totals / batches
    return Update(n, float(reward_imps.mean()), p, c, e)


def evaluate(tables: Sequence[Table], models: Models, holdout: Deals, n: int) -> list[TableScore]:
    """Each playable table on the first `n` held-out deals, played both ways
    round, each model taking its likeliest call."""
    boards, par = holdout.boards[:n], holdout.par[:n]
    scores = []
    for table in _playable(tables, models.runs):
        ns_imps = []
        for t in (table, table.swapped()):
            biddings, _ = bid_boards(boards, [t] * len(boards), models, greedy=True)
            ns_imps.append(
                np.array(
                    [
                        result(b, bid, int(p)).ns_imps
                        for b, bid, p in zip(boards, biddings, par, strict=True)
                    ]
                )
            )
        straight, swapped = ns_imps
        scores.append(
            TableScore(
                str(table),
                len(boards),
                float((straight.mean() - swapped.mean()) / 2),
                float((swapped.mean() - straight.mean()) / 2),
                float(np.abs(np.concatenate(ns_imps)).mean()),
            )
        )
    return scores


def _save(run: Path, lr: Learner, round_: int) -> None:
    folder = run / lr.name
    lr.policy.save(folder / f"round-{round_:04d}.pt")
    lr.policy.save(folder / "latest.pt")
    torch.save(
        {
            "round": round_,
            "critic": lr.critic.state_dict(),
            "policy_opt": lr.policy_opt.state_dict(),
            "critic_opt": lr.critic_opt.state_dict(),
        },
        folder / "training.pt",
    )


def _restore(run: Path, learners: dict[str, Learner]) -> int:
    """Load each learner's latest weights and training state; the round they
    were saved at."""
    rounds = set()
    for lr in learners.values():
        folder = run / lr.name
        if not (folder / "training.pt").is_file():
            raise FileNotFoundError(f"nothing saved for learner {lr.name} in {run}")
        lr.policy.load_state_dict(Policy.load(folder / "latest.pt").state_dict())
        state = torch.load(folder / "training.pt", map_location="cpu")
        lr.critic.load_state_dict(state["critic"])
        lr.policy_opt.load_state_dict(state["policy_opt"])
        lr.critic_opt.load_state_dict(state["critic_opt"])
        rounds.add(state["round"])
    if len(rounds) != 1:
        raise ValueError(f"the learners were saved at different rounds: {sorted(rounds)}")
    return rounds.pop()
