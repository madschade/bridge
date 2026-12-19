'use strict';
/* bidc's documentation page. Its data is window.bidcDocs, from data.js, which `just bid proofs` writes
   (bid/ProofMap.lean): every module of the compiler with its source and where it names a declaration, every
   declaration with its statement, the theorems about each, what each uses, and the main theorems.

   Views, by the address after `#`: spec, proved, unproved, and code: the map of the files
   (`code`, `folder=<path>`, `uses=<theorem>`), a file (`file=<path>`) or a declaration in its file (`decl=<name>`). */
(() => {
const data = window.bidcDocs;
const view = document.getElementById('view');
const GITHUB = 'https://github.com/madschade/bridge/blob/main/bid/';
const html = s => String(s).replace(/[&<>"]/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]));
const num = n => n.toLocaleString('en-US');
const plural = (n, one, many = one + 's') => `${num(n)} ${n === 1 ? one : many}`;
const percent = x => x === null ? '–' : `${Math.round(100 * x)}%`;
const short = name => name.replace(/^Bid\./, '');

if (!data) { view.innerHTML = '<p class="pad quiet">data.js is missing: run <code>just bid proofs</code>.</p>'; return; }

/* ------------------------------------------------------------ what the data says */
const modules = data.modules, decls = data.decls, mains = data.results;
const isTheorem = d => d.k === 'theorem';
const isFunction = d => d.k === 'def';
const isMain = new Set(mains);
for (const d of decls) { d.theoremsAbout = []; d.usedBy = []; d.mainsUsing = new Set(d.r || []); }
decls.forEach((d, i) => {
  d.id = i;
  for (const j of d.a || []) decls[j].theoremsAbout.push(i);
  for (const j of d.u || []) decls[j].usedBy.push(i);
});
const byName = new Map(decls.map(d => [d.n, d]));
modules.forEach((m, i) => {
  m.id = i; m.decls = decls.filter(d => d.m === i);
  m.theorems = m.decls.filter(isTheorem); m.functions = m.decls.filter(isFunction);
  m.covered = m.functions.filter(d => d.theoremsAbout.length).length;
  const counted = m.theorems.length + m.functions.length;
  m.share = counted ? (m.theorems.length + m.covered) / counted : null;
  m.mainsUsing = new Set(m.decls.flatMap(d => [...d.mainsUsing]));
  m.part = m.path.split('/')[1]?.replace(/\.lean$/, '') || m.path;
});
const byPath = new Map(modules.map(m => [m.path, m]));
const trusted = [...new Set(decls.flatMap(d => d.x || []))].map(i => decls[i]);
const inSpec = d => modules[d.m].name.startsWith('Bid.Spec.');

/* The folders, each with its files and subfolders, and totals over them. */
function folderTree() {
  const root = {path: '', name: 'bid', folders: [], files: []}, at = new Map([['', root]]);
  for (const m of modules) {
    const parts = m.path.split('/');
    let here = root;
    for (let k = 0; k < parts.length - 1; k++) {
      const path = parts.slice(0, k + 1).join('/');
      if (!at.has(path)) { const f = {path, name: parts[k], folders: [], files: [], up: here}; at.set(path, f); here.folders.push(f); }
      here = at.get(path);
    }
    here.files.push(m); m.folder = here;
  }
  const total = f => {
    f.lines = 0; f.counted = 0; f.provedCount = 0; f.theoremCount = 0; f.mainsUsing = new Set();
    for (const g of f.folders) { total(g); f.lines += g.lines; f.counted += g.counted; f.provedCount += g.provedCount; f.theoremCount += g.theoremCount; g.mainsUsing.forEach(k => f.mainsUsing.add(k)); }
    for (const m of f.files) {
      f.lines += m.lines; f.counted += m.theorems.length + m.functions.length; f.provedCount += m.theorems.length + m.covered;
      f.theoremCount += m.theorems.length; m.mainsUsing.forEach(k => f.mainsUsing.add(k));
    }
    f.share = f.counted ? f.provedCount / f.counted : null;
  };
  total(root);
  return {root, at};
}
const tree = folderTree();

/* ------------------------------------------------------------ text: Markdown and links */
// A name in backticks links to what it names: a declaration (by its full name or a unique ending) or a file
// (`Build/NodeLemmas`).
const endings = new Map();
for (const d of decls) {
  const parts = d.n.split('.');
  for (let k = 1; k < parts.length; k++) {
    const tail = parts.slice(k).join('.');
    if (!endings.has(tail)) endings.set(tail, []);
    endings.get(tail).push(d);
  }
}
function target(word) {
  const file = modules.find(m => m.path === `Bid/${word}.lean` || m.path === `${word}.lean`);
  if (file) return `#file=${encodeURIComponent(file.path)}`;
  const exact = byName.get(word) || byName.get('Bid.' + word);
  if (exact) return `#decl=${encodeURIComponent(exact.n)}`;
  const some = (endings.get(word) || []).filter(d => d.k !== 'instance');
  const best = some.length === 1 ? some[0] : some.filter(d => isMain.has(d.id)).length === 1 ? some.find(d => isMain.has(d.id)) : null;
  return best ? `#decl=${encodeURIComponent(best.n)}` : null;
}
function inline(text) {
  return text.split('`').map((piece, k) => {
    if (k % 2) { const to = target(piece); const c = `<code>${html(piece)}</code>`; return to ? `<a href="${to}">${c}</a>` : c; }
    return html(piece)
      .replace(/\[([^\]]+)\]\(([^)\s]+)\)/g, (_, t, u) => `<a href="${u}">${t}</a>`)
      .replace(/\*\*([^*]+)\*\*/g, '<b>$1</b>');
  }).join('');
}
function markdown(text) {
  const out = [], lines = (text || '').split('\n');
  for (let i = 0; i < lines.length;) {
    const line = lines[i], bare = line.trim();
    if (bare.startsWith('```')) {
      const body = []; i++;
      while (i < lines.length && !lines[i].trim().startsWith('```')) body.push(lines[i++]);
      i++; out.push(`<pre>${html(body.join('\n'))}</pre>`);
    } else if (bare.startsWith('|')) {
      const rows = [];
      while (i < lines.length && lines[i].trim().startsWith('|')) rows.push(lines[i++].trim());
      const cells = r => r.replace(/^\||\|$/g, '').split('|').map(c => c.trim());
      const body = rows.filter((r, k) => !(k === 1 && /^[|\s:-]+$/.test(r)));
      out.push('<table>' + body.map((r, k) => '<tr>' + cells(r).map(c => k ? `<td>${inline(c)}</td>` : `<th>${inline(c)}</th>`).join('') + '</tr>').join('') + '</table>');
    } else if (/^[-*] /.test(bare)) {
      const items = [];
      while (i < lines.length && lines[i].trim()) {
        if (/^\s*[-*] /.test(lines[i])) items.push(lines[i].trim().slice(2)); else items[items.length - 1] += ' ' + lines[i].trim();
        i++;
      }
      out.push('<ul>' + items.map(t => `<li>${inline(t)}</li>`).join('') + '</ul>');
    } else if (/^#{1,4} /.test(bare)) {
      out.push(`<h3>${inline(bare.replace(/^#+ /, ''))}</h3>`); i++;
    } else if (!bare) { i++; }
    else {
      const para = [];
      while (i < lines.length && lines[i].trim() && !/^(\||```|[-*] |#{1,4} )/.test(lines[i].trim())) para.push(lines[i++].trim());
      out.push(`<p>${inline(para.join(' '))}</p>`);
    }
  }
  return `<div class="md">${out.join('')}</div>`;
}

/* ------------------------------------------------------------ colours */
let colours = {};
function readColours() {
  const css = getComputedStyle(document.documentElement), get = k => css.getPropertyValue(k).trim();
  colours = {none: get('--none'), berry: get('--berry'), cool: get('--cool'), wash: get('--wash'), rule: get('--rule')};
}
const channels = hex => [1, 3, 5].map(k => parseInt(hex.slice(k, k + 2), 16));
function blend(from, to, t) { const a = channels(from), b = channels(to); return `rgb(${a.map((v, k) => Math.round(v + (b[k] - v) * t))})`; }
// Most files are mostly proved, so the scale spends most of its range near the top.
const shade = share => share === null ? colours.none : blend(colours.none, colours.berry, 0.08 + 0.92 * share ** 2.2);
function readable(colour) {
  const [r, g, b] = colour.startsWith('#') ? channels(colour) : colour.match(/\d+/g).map(Number);
  return 0.299 * r + 0.587 * g + 0.114 * b > 150 ? 'light' : 'dark';
}

/* ------------------------------------------------------------ declarations */
const declHref = d => `#decl=${encodeURIComponent(d.n)}`;
const declLink = d => `<a href="${declHref(d)}"${inSpec(d) ? ' class="spec" title="in the spec"' : ''}>${html(short(d.n))}</a>`;
const sourceHref = d => GITHUB + modules[d.m].path + '#L' + d.l;
function pills(d) {
  const out = [];
  if (isMain.has(d.id)) out.push('<span class="pill main">main theorem</span>');
  if (d.x) out.push(`<span class="pill trust" title="Rests on ${html(d.x.map(j => short(decls[j].n)).join(', '))}, checked by native_decide">trusts compiled code</span>`);
  if (inSpec(d)) out.push('<span class="pill spec">spec</span>');
  if (!isTheorem(d) && !isFunction(d)) out.push(`<span class="pill">${d.k}</span>`);
  return out.join(' ');
}
function card(d, footer = '') {
  let h = `<div class="card"><div class="head"><a class="name" href="${declHref(d)}">${html(short(d.n))}</a>${pills(d)}</div>`;
  if (d.d) h += markdown(d.d);
  if (d.s) h += `<pre>${html(d.s)}</pre>`;
  const about = (d.a || []).map(j => decls[j]);
  if (about.length) h += `<div class="mini">about ${about.map(declLink).join(', ')}</div>`;
  return h + footer + '</div>';
}

/* ------------------------------------------------------------ the reading pages */
function spec() {
  const specModules = modules.filter(m => m.name.startsWith('Bid.Spec'));
  const groups = new Map();
  for (const m of specModules) { const g = m.path.split('/').slice(2, -1).join('/') || 'Spec'; groups.has(g) || groups.set(g, []); groups.get(g).push(m); }
  let h = `<div class="page"><h1>Spec <span class="quiet">Bid/Spec</span></h1>`;
  for (const [g, ms] of groups) {
    h += `<h3>${html(g)}</h3><ul class="files">` + ms.map(m => `<li><a href="#file=${encodeURIComponent(m.path)}">${html(m.path.split('/').pop())}</a><span class="what">${inline(m.doc.split('\n\n')[0].replace(/\s+/g, ' '))}</span><span class="quiet">${num(m.lines)} lines</span></li>`).join('') + '</ul>';
  }
  const table = (title, file, rows) => `<h3>${html(title)} <span class="quiet">${rows.length} · ${html(file)}</span></h3>
    <table class="prelude"><tbody>${rows.map(r => `<tr><td><a href="${GITHUB}${html(r.f)}#L${r.l}"><code>${html(r.h)}</code></a></td><td><code>${html(r.b)}</code></td></tr>`).join('')}</tbody></table>`;
  return h + `<h2>Prelude <span class="quiet">prelude/</span></h2>`
    + table('Conditions', 'prelude/conditions.bid', data.conditions || [])
    + table('Call classes', 'prelude/classes.bid', data.classes || []) + '</div>';
}
function proved() {
  const byPart = new Map();
  for (const i of mains) { const p = modules[decls[i].m].part; byPart.has(p) || byPart.set(p, []); byPart.get(p).push(decls[i]); }
  let h = `<div class="page"><h1>Main theorems <span class="quiet">documented theorems nothing else uses</span></h1>`;
  for (const [p] of byPart) {
    h += `<h2>${html(p)}</h2>`;
    h += byPart.get(p).map(d => card(d, `<div class="mini"><a href="#uses=${encodeURIComponent(d.n)}">show what its proof uses</a> · its proof uses ${plural(decls.filter(x => x !== d && x.mainsUsing.has(mains.indexOf(d.id))).length, 'declaration')}</div>`)).join('');
  }
  return h + `<h2>Proved by <code>native_decide</code></h2>${trusted.map(card).join('')}</div>`;
}
function unproved() {
  const none = modules.filter(m => m.share === 0);
  const gaps = modules.filter(m => !m.name.startsWith('Bid.Spec')).map(m => [m, m.functions.filter(d => !d.theoremsAbout.length)]).filter(([m, fs]) => fs.length && !none.includes(m));
  return `<div class="page"><h1>Not proved</h1>
    <h2>Files with nothing proved</h2>
    <ul class="files">${none.map(m => `<li><a href="#file=${encodeURIComponent(m.path)}">${html(m.path)}</a><span class="what">${inline(m.doc.split('\n\n')[0].replace(/\s+/g, ' '))}</span></li>`).join('')}</ul>
    <h2>Functions no theorem's statement names <span class="quiet">outside the spec</span></h2>
    ${gaps.map(([m, fs]) => `<details><summary><code>${html(m.path)}</code>: ${fs.length} of ${m.functions.length}</summary><div class="mini" style="margin:4px 0 10px 18px">${fs.map(declLink).join(', ')}</div></details>`).join('')}
  </div>`;
}

/* ------------------------------------------------------------ the code view */
let currentFolder = tree.root, highlight = -1;
function treeHtml(folder, open) {
  const files = folder.files.slice().sort((a, b) => a.path.localeCompare(b.path));
  const folders = folder.folders.slice().sort((a, b) => a.name.localeCompare(b.name));
  return '<ul>' + folders.map(f => `<li class="folder${open.has(f.path) ? '' : ' shut'}" data-path="${html(f.path)}"><span>${html(f.name)}</span>${treeHtml(f, open)}</li>`).join('')
    + files.map(m => `<li><a href="#file=${encodeURIComponent(m.path)}" data-file="${html(m.path)}"><span class="dot" style="background:${shade(m.share)}"></span>${html(m.path.split('/').pop())}</a></li>`).join('') + '</ul>';
}
function openFolders(path) {
  const open = new Set(['Bid']);
  const parts = (path || '').split('/');
  for (let k = 1; k <= parts.length; k++) open.add(parts.slice(0, k).join('/'));
  return open;
}

// A squarified treemap (Bruls, Huizing and van Wijk, 2000): items laid out in rows along the shorter side of the
// space left, each row kept while adding an item makes its worst aspect ratio no worse.
function squarify(items, box) {
  const total = items.reduce((s, it) => s + it.weight, 0);
  const scale = (box.w * box.h) / (total || 1);
  const queue = items.slice().sort((a, b) => b.weight - a.weight).map(it => ({it, area: Math.max(it.weight, 1) * scale}));
  const placed = [];
  let space = {...box};
  const worstRatio = (row, side) => {
    const sum = row.reduce((s, r) => s + r.area, 0), big = Math.max(...row.map(r => r.area)), small = Math.min(...row.map(r => r.area));
    return Math.max((side * side * big) / (sum * sum), (sum * sum) / (side * side * small));
  };
  while (queue.length) {
    const side = Math.min(space.w, space.h), row = [queue.shift()];
    while (queue.length && worstRatio([...row, queue[0]], side) <= worstRatio(row, side)) row.push(queue.shift());
    const sum = row.reduce((s, r) => s + r.area, 0);
    if (space.w >= space.h) {
      const width = sum / space.h; let y = space.y;
      for (const r of row) { const h = r.area / width; placed.push({it: r.it, x: space.x, y, w: width, h}); y += h; }
      space = {x: space.x + width, y: space.y, w: space.w - width, h: space.h};
    } else {
      const height = sum / space.w; let x = space.x;
      for (const r of row) { const w = r.area / height; placed.push({it: r.it, x, y: space.y, w, h: height}); x += w; }
      space = {x: space.x, y: space.y + height, w: space.w, h: space.h - height};
    }
  }
  return placed;
}
const usesMain = node => highlight >= 0 && node.mainsUsing.has(highlight);
const tileColour = node => highlight >= 0 ? (usesMain(node) ? colours.berry : colours.none) : shade(node.share);
// The tiles of a folder drawn in a box `width` by `height` pixels; a folder tile holds its own tiles while there is
// room for them to be read.
const HEADER = 22, ROOM = {w: 70, h: 54};
function tiles(folder, width, height) {
  const items = [...folder.folders.map(f => ({weight: f.lines, node: f, folder: true})), ...folder.files.map(m => ({weight: m.lines, node: m, folder: false}))];
  return squarify(items, {x: 0, y: 0, w: 100, h: 100}).map(({it, x, y, w, h}) => {
    const n = it.node, style = `left:${x}%;top:${y}%;width:${w}%;height:${h}%`;
    const pw = (w / 100) * width, ph = (h / 100) * height;
    if (it.folder) {
      const roomy = pw > ROOM.w && ph > ROOM.h + HEADER;
      return `<div class="tile folder" data-folder="${html(n.path)}" style="${style}" title="${html(n.path)}/ · ${percent(n.share)} proved">
        ${ph > 18 && pw > 30 ? `<div class="label">${html(n.name)}</div>` : ''}
        ${roomy ? `<div class="inner" style="top:${HEADER}px">${tiles(n, pw - 6, ph - HEADER - 3)}</div>` : ''}</div>`;
    }
    const colour = tileColour(n), sub = `${percent(n.share)} proved · ${plural(n.theorems.length, 'theorem')}`;
    return `<div class="tile ${readable(colour)}" data-file="${html(n.path)}" style="${style};background:${colour}" title="${html(n.path)} · ${sub}">
      ${pw > 44 && ph > 18 ? `<div class="label">${html(n.path.split('/').pop().replace(/\.lean$/, ''))}</div>` : ''}
      ${pw > 90 && ph > 40 ? `<div class="sub">${sub}</div>` : ''}</div>`;
  }).join('');
}
// The board's size in pixels: the middle column, less its bars and margins.
function boardSize() {
  const middle = document.getElementById('middle');
  const w = (middle ? middle.clientWidth : innerWidth - 250) - 28, h = (middle ? middle.clientHeight : innerHeight - 50) - 110;
  return {w: Math.max(w, 300), h: Math.max(h, 420)};
}
function mapHtml() {
  const trail = [];
  for (let f = currentFolder; f; f = f.up) trail.unshift(f);
  const options = mains.map((i, k) => `<option value="${k}"${k === highlight ? ' selected' : ''}>what ${html(short(decls[i].n))}'s proof uses</option>`).join('');
  const key = highlight >= 0
    ? `<span><span class="chip" style="background:${colours.berry}"></span>used by ${html(short(decls[mains[highlight]].n))}'s proof</span><span><span class="chip" style="background:${colours.none}"></span>not used</span>`
    : `<span>nothing proved</span><span class="grad" style="background:linear-gradient(90deg,${shade(0)},${shade(0.5)},${shade(1)})"></span><span>all proved: its theorems, and functions some theorem is about</span>`;
  return `<div class="mapbar"><span class="trail">${trail.map(f => `<a data-folder="${html(f.path)}">${html(f.name)}</a>`).join(' / ')}</span>
      <select id="colour"><option value="-1">colour: how much is proved</option>${options}</select></div>
    <div class="key">${key}</div>
    <div class="board">${tiles(currentFolder, boardSize().w, boardSize().h)}</div>`;
}

const KEYWORDS = /\b(def|theorem|lemma|structure|inductive|class|instance|where|by|have|let|match|with|fun|if|then|else|do|return|for|in|namespace|end|open|import|section|variable|private|protected|abbrev|deriving|partial|mutual|termination_by|decreasing_by|show|from|calc|unsafe|example|set_option|attribute|mut)\b/g;
const rendered = new Map();
// A file's source as HTML lines: comments and strings marked, keywords bold, and each name Lean resolved to a
// declaration of the compiler a link to it.
function sourceHtml(m) {
  if (rendered.has(m.id)) return rendered.get(m.id);
  const lines = m.src.split('\n'), links = new Map();
  for (let k = 0; k < m.refs.length; k += 4) {
    const [line, from, to, t] = m.refs.slice(k, k + 4);
    links.has(line) || links.set(line, []); links.get(line).push({from, to, t});
  }
  const marks = new Array(lines.length + 1).fill(null);
  for (const d of m.decls) {
    let colour = null;
    if (isTheorem(d)) colour = colours.berry;
    else if (isFunction(d)) colour = d.theoremsAbout.length ? blend(colours.none, colours.berry, 0.45) : colours.rule;
    if (colour) for (let l = d.l; l <= d.e; l++) marks[l] = colour;
  }
  let depth = 0;
  const out = lines.map((text, k) => {
    const n = k + 1, kind = new Array(text.length).fill('');
    for (let i = 0; i < text.length;) {
      if (depth > 0) {
        if (text.startsWith('/-', i)) { depth++; kind[i] = kind[i + 1] = 'com'; i += 2; }
        else if (text.startsWith('-/', i)) { depth--; kind[i] = kind[i + 1] = 'com'; i += 2; }
        else kind[i++] = 'com';
      } else if (text.startsWith('--', i)) { kind.fill('com', i); break; }
      else if (text.startsWith('/-', i)) { depth = 1; kind[i] = kind[i + 1] = 'com'; i += 2; }
      else if (text[i] === '"') {
        let j = i + 1; while (j < text.length && text[j] !== '"') j += text[j] === '\\' ? 2 : 1;
        kind.fill('str', i, Math.min(j + 1, text.length)); i = j + 1;
      } else i++;
    }
    const here = (links.get(n) || []).filter(r => r.to <= text.length && !kind[r.from]);
    const cuts = new Set([0, text.length]);
    for (let i = 1; i < text.length; i++) if (kind[i] !== kind[i - 1]) cuts.add(i);
    for (const r of here) { cuts.add(r.from); cuts.add(r.to); }
    const at = [...cuts].sort((a, b) => a - b);
    let body = '';
    for (let c = 0; c + 1 < at.length; c++) {
      const a = at[c], b = at[c + 1], piece = text.slice(a, b), link = here.find(r => r.from === a && r.to === b);
      if (link) {
        const d = decls[link.t], own = d.m === m.id && n >= d.l && n <= d.l + 2;
        body += `<a class="ref${own ? ' def' : ''}" href="${declHref(d)}" title="${html(short(d.n))}">${html(piece)}</a>`;
      } else if (kind[a]) body += `<span class="${kind[a]}">${html(piece)}</span>`;
      else body += html(piece).replace(KEYWORDS, '<span class="kw">$1</span>');
    }
    return `<div class="ln" id="L${n}"><span class="mark" style="background:${marks[n] || 'transparent'}"></span><span class="num">${n}</span><span class="txt">${body || ' '}</span></div>`;
  }).join('');
  rendered.set(m.id, out);
  return out;
}
function fileHtml(m) {
  const pillsLine = [`${num(m.lines)} lines`, plural(m.theorems.length, 'theorem'), `${m.covered} of ${m.functions.length} functions with a theorem about them`, `used by ${m.mainsUsing.size} of ${mains.length} main theorems`];
  return `<div class="filehead"><h2>${html(m.name)}</h2>
    <p class="mini"><a href="${GITHUB + m.path}">${html(m.path)} on GitHub</a> · ${pillsLine.join(' · ')}</p>
    ${m.doc ? markdown(m.doc) : ''}
    <div class="legend"><span><i style="background:${colours.berry}"></i>a theorem</span>
      <span><i style="background:${blend(colours.none, colours.berry, 0.45)}"></i>a function some theorem is about</span>
      <span><i style="background:${colours.rule}"></i>a function no theorem is about</span>
      <span>names link to their definitions</span></div></div>
    <div class="src">${sourceHtml(m)}</div>`;
}
function declPanel(d) {
  const list = (title, ds) => ds.length ? `<h3>${title} <span class="quiet">${ds.length}</span></h3><div class="links">${ds.slice(0, 200).map(declLink).join(' ')}${ds.length > 200 ? ' …' : ''}</div>` : '';
  const uses = (d.u || []).map(j => decls[j]).filter(x => x.k !== 'instance');
  const usedBy = d.usedBy.map(j => decls[j]);
  const about = (d.a || []).map(j => decls[j]);
  const mainsUsing = [...d.mainsUsing].map(k => decls[mains[k]]).filter(x => x !== d);
  let h = `<button class="close" title="Close" data-close>×</button>
    <div class="mini">${d.k} in <a href="#file=${encodeURIComponent(modules[d.m].path)}">${html(modules[d.m].path)}</a>, line ${d.l}</div>
    <h2 style="font:600 15px var(--code-font);margin:4px 0 6px;overflow-wrap:anywhere">${html(short(d.n))}</h2><div>${pills(d)}</div>`;
  if (d.d) h += markdown(d.d);
  if (d.s) h += `<pre>${html(d.s)}</pre>`;
  if (isTheorem(d)) h += list('About', about);
  else h += d.theoremsAbout.length ? list('Theorems about it', d.theoremsAbout.map(j => decls[j])) : (isFunction(d) ? '<h3>Theorems about it <span class="quiet">0</span></h3>' : '');
  h += list('Uses', uses) + list('Used by', usedBy) + list('Main theorems whose proofs use it', mainsUsing);
  return h + `<p class="mini" style="margin-top:16px"><a href="${sourceHref(d)}">on GitHub</a></p>`;
}
function codeView(route) {
  const decl = route.decl ? byName.get(route.decl) : null;
  const file = decl ? modules[decl.m] : route.file ? byPath.get(route.file) : null;
  if (route.folder !== undefined) currentFolder = tree.at.get(route.folder) || tree.root;
  if (route.uses) highlight = mains.findIndex(i => decls[i].n === route.uses);
  else if (route.folder === '') highlight = -1;
  const open = openFolders(file ? file.folder.path : currentFolder.path);
  view.innerHTML = `<div class="code${decl ? ' with-decl' : ''}">
    <nav class="tree"><div class="mini" style="padding:0 4px 6px"><a href="#code">map of every file</a></div>${treeHtml(tree.root, open)}</nav>
    <section class="middle" id="middle">${file ? fileHtml(file) : mapHtml()}</section>
    <aside class="side">${decl ? declPanel(decl) : ''}</aside></div>`;
  if (!file) document.getElementById('middle').innerHTML = mapHtml();
  if (file) {
    view.querySelector(`.tree a[data-file="${CSS.escape(file.path)}"]`)?.classList.add('here');
    if (decl) {
      for (let l = decl.l; l <= decl.e; l++) document.getElementById('L' + l)?.classList.add('lit');
      document.getElementById('L' + decl.l)?.scrollIntoView({block: 'center'});
    }
  }
}

/* ------------------------------------------------------------ routing */
function route() {
  const q = new URLSearchParams(location.hash.slice(1)), first = [...q.keys()][0] || 'code';
  return {tab: ['spec', 'proved', 'unproved'].includes(first) ? first : 'code',
          file: q.get('file'), decl: q.get('decl'), folder: q.has('folder') ? q.get('folder') : first === 'code' ? '' : undefined, uses: q.get('uses')};
}
function show() {
  const r = route();
  for (const a of document.querySelectorAll('.tabs a')) a.classList.toggle('on', a.dataset.tab === r.tab);
  if (r.tab === 'code') codeView(r);
  else { view.innerHTML = ({spec, proved, unproved}[r.tab])(); view.scrollTop = 0; }
  document.title = r.decl ? `${short(r.decl)} · bidc` : r.file ? `${r.file} · bidc` : 'bidc';
}
window.addEventListener('hashchange', show);
let resizing = 0;
window.addEventListener('resize', () => {
  clearTimeout(resizing);
  resizing = setTimeout(() => { const board = document.querySelector('.board'); if (board) document.getElementById('middle').innerHTML = mapHtml(); }, 120);
});
view.addEventListener('click', e => {
  const folder = e.target.closest('[data-folder]'), file = e.target.closest('.tile[data-file]'), shut = e.target.closest('.tree .folder > span');
  if (shut) { shut.parentElement.classList.toggle('shut'); return; }
  if (e.target.closest('[data-close]')) { const r = route(); location.hash = r.decl ? `file=${encodeURIComponent(modules[byName.get(r.decl).m].path)}` : 'code'; return; }
  if (file) { location.hash = `file=${encodeURIComponent(file.dataset.file)}`; return; }
  if (folder) {
    const f = tree.at.get(folder.dataset.folder) || tree.root;
    currentFolder = f; document.getElementById('middle').innerHTML = mapHtml();
    history.replaceState(null, '', `#folder=${encodeURIComponent(f.path)}`);
  }
});
view.addEventListener('change', e => {
  if (e.target.id !== 'colour') return;
  highlight = +e.target.value;
  document.getElementById('middle').innerHTML = mapHtml();
  history.replaceState(null, '', highlight >= 0 ? `#uses=${encodeURIComponent(decls[mains[highlight]].n)}` : `#folder=${encodeURIComponent(currentFolder.path)}`);
});

/* ------------------------------------------------------------ finding */
const find = document.getElementById('find'), found = document.getElementById('found');
let hits = [], at = 0;
function search(text) {
  const q = text.trim().toLowerCase();
  if (!q) { found.hidden = true; return; }
  const scored = [];
  for (const m of modules) if (m.path.toLowerCase().includes(q)) scored.push([0, m.path.length, {label: m.path, what: 'file', href: `#file=${encodeURIComponent(m.path)}`}]);
  for (const d of decls) {
    const name = d.n.toLowerCase(); if (!name.includes(q)) continue;
    const last = name.slice(name.lastIndexOf('.') + 1);
    scored.push([last === q ? 0 : last.startsWith(q) ? 1 : 2, name.length, {label: short(d.n), what: `${d.k} · ${modules[d.m].path.split('/').pop()}`, href: declHref(d)}]);
  }
  scored.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  hits = scored.slice(0, 40).map(s => s[2]); at = 0;
  found.innerHTML = hits.length ? hits.map((h, k) => `<li data-k="${k}"${k ? '' : ' class="at"'}><span class="who">${html(h.label)}</span><span class="what">${html(h.what)}</span></li>`).join('') : '<li><span class="what">nothing found</span></li>';
  found.hidden = false;
}
function go(k) { const h = hits[k]; if (!h) return; found.hidden = true; find.blur(); location.hash = h.href.slice(1); }
find.addEventListener('input', () => search(find.value));
find.addEventListener('keydown', e => {
  const step = e.key === 'ArrowDown' ? 1 : e.key === 'ArrowUp' ? -1 : 0;
  if (step) { at = Math.max(0, Math.min(hits.length - 1, at + step)); [...found.children].forEach((li, k) => li.classList.toggle('at', k === at)); e.preventDefault(); }
  else if (e.key === 'Enter') go(at);
  else if (e.key === 'Escape') { found.hidden = true; find.blur(); }
});
found.addEventListener('mousedown', e => { const li = e.target.closest('[data-k]'); if (li) { e.preventDefault(); go(+li.dataset.k); } });
find.addEventListener('blur', () => setTimeout(() => { found.hidden = true; }, 150));
document.addEventListener('keydown', e => { if (e.key === '/' && !e.target.matches('input, select, textarea')) { e.preventDefault(); find.focus(); } });

/* ------------------------------------------------------------ theme */
const THEME_KEY = 'bidc-docs-theme';
function setTheme(theme) { document.documentElement.dataset.theme = theme; readColours(); rendered.clear(); }
let saved = null; try { saved = localStorage.getItem(THEME_KEY); } catch {}
setTheme(saved || (matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light'));
document.getElementById('theme').addEventListener('click', () => {
  const next = document.documentElement.dataset.theme === 'dark' ? 'light' : 'dark';
  try { localStorage.setItem(THEME_KEY, next); } catch {}
  setTheme(next); show();
});

show();
})();
