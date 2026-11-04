from bridgetypes.doubled import Doubled
from bridgetypes.seats import Seat
from bridgetypes.suits import Strain
from bridgetypes.vulnerability import Vulnerability
from score.chicago import Chicago

C, D, H, S, NT = Strain
X0, X1, X2 = Doubled
N, E, _, W = Seat
SOUTH = Seat.SOUTH


def play(*deals):
    game = Chicago()
    for d in deals:
        game = game.passed_out() if d is None else game.record(*d)
    return game


def test_dealer_and_vulnerability_go_round_the_table():
    game = Chicago()
    seen = []
    for _ in range(4):
        seen.append((game.deal, game.dealer, game.vulnerability))
        game = game.record(1, C, X0, N, 7)
    V = Vulnerability
    assert seen == [(1, N, V.NONE), (2, E, V.EW), (3, SOUTH, V.NS), (4, W, V.ALL)]
    assert game.over


def test_a_game_scores_the_game_bonus_at_once():
    assert play((4, S, X0, N, 10)).scores == (420,)
    assert play((1, C, X0, N, 7), (3, NT, X0, E, 9)).scores == (20, -600)


def test_part_scores_carry_until_one_side_makes_game():
    game = play((2, H, X0, N, 8), (2, S, X0, SOUTH, 8))
    assert game.scores == (60, 360)
    assert game.parts == (0, 0)


def test_a_game_cancels_the_other_sides_part_score():
    game = play((2, H, X0, N, 8), (4, S, X0, E, 10))
    assert game.parts == (0, 0)
    assert game.scores == (60, -620)


def test_a_part_score_on_the_fourth_deal_earns_100():
    game = play(*[(1, C, X0, E, 7)] * 3, (1, NT, X0, N, 7))
    assert game.scores[-1] == 140


def test_going_down_scores_for_the_defenders_by_declarers_vulnerability():
    assert play((1, C, X0, N, 7), (1, C, X0, N, 7), (4, S, X0, SOUTH, 9)).scores[-1] == -100
    assert play((2, H, X1, N, 7)).scores == (-100,)


def test_doubled_contracts_count_doubled_trick_points_towards_game():
    assert play((2, H, X1, N, 8)).scores == (470,)


def test_a_passed_out_deal_is_dealt_again():
    game = play(None)
    assert game.deal == 1 and game.dealer is N
