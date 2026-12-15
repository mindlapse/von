/* Von site — interactive diagrams.
 *
 * Every widget is built from a `data-viz` name and a `data-args` JSON blob embedded in the
 * page, so nothing is fetched: the site works from file:// with no server.  Widgets are
 * registered in `WIDGETS`; each receives (canvas, args) and returns nothing.
 *
 * The set model used by several widgets is deliberately tiny: a hereditarily finite set is
 * a nested array of distinct sets.  `canon` dedupes and sorts, `codeOf` implements the
 * library's definition A(x) = Σ_{y ∈ x} 2^(A y), `rankOf` implements rank = sup(rank y)+1.
 */
'use strict';

const NS = 'http://www.w3.org/2000/svg';

/* ---------------------------------------------------------------- tiny helpers */

function el(tag, attrs = {}, kids = []) {
  const n = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === null || v === undefined) continue;
    if (k === 'class') n.className = v;
    else if (k === 'html') n.innerHTML = v;
    else if (k === 'text') n.textContent = v;
    else n.setAttribute(k, v);
  }
  for (const kid of [].concat(kids)) {
    if (kid === null || kid === undefined) continue;
    n.appendChild(typeof kid === 'string' ? document.createTextNode(kid) : kid);
  }
  return n;
}

function s(tag, attrs = {}, kids = []) {
  const n = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === null || v === undefined) continue;
    if (k === 'text') { n.textContent = v; continue; }
    n.setAttribute(k, v);
  }
  for (const kid of [].concat(kids)) if (kid) n.appendChild(typeof kid === 'string' ? document.createTextNode(kid) : kid);
  return n;
}

function clear(n) { while (n.firstChild) n.removeChild(n.firstChild); }
function clamp(x, lo, hi) { return Math.max(lo, Math.min(hi, x)); }

/* ---------------------------------------------------------------- set model */

function canon(spec) {
  // spec: array (possibly nested arrays); scalars are ignored. Distinct children only.
  const key = x => JSON.stringify(x);
  const seen = new Map();
  for (const kid of [].concat(spec || [])) {
    const c = Array.isArray(kid) ? canon(kid) : [];
    seen.set(key(c), c);
  }
  const out = [...seen.values()];
  // order by code, so a set prints the way a reader expects: ∅ first
  out.sort((a, b) => codeOf(a) - codeOf(b));
  return out;
}

function codeOf(set) {
  let sum = 0;
  for (const kid of set) sum += Math.pow(2, codeOf(kid));
  return sum;
}

function rankOf(set) {
  let r = 0;
  for (const kid of set) r = Math.max(r, rankOf(kid) + 1);
  return r;
}

function cardOf(set) { return set.length; }

function setText(set) {
  if (set.length === 0) return '∅';
  return '{' + set.map(setText).join(', ') + '}';
}

function childrenOf(set) { return set; }

function elemsSorted(set) { return [...set]; }

function edgesOf(set) {
  // membership edges (child -> parent) over the transitive closure
  const out = [];
  const seen = new Set();
  (function walk(node, parentKey) {
    const k = JSON.stringify(node);
    if (parentKey !== null) out.push([k, parentKey]);
    if (seen.has(k + '|' + parentKey)) return;
    for (const kid of node) walk(kid, k);
  })(set, null);
  return out;
}

function closureNodes(set) {
  const nodes = new Map();
  (function walk(node, depth) {
    const k = JSON.stringify(node);
    if (!nodes.has(k)) nodes.set(k, { key: k, set: node, rank: rankOf(node), code: codeOf(node) });
    for (const kid of node) walk(kid, depth + 1);
  })(set, 0);
  return [...nodes.values()];
}

/* dec(n): the set with Ackermann code n, by the library's recursion. */
function dec(n) {
  const out = [];
  let i = 0;
  while ((1 << i) <= n) {
    if ((n >> i) & 1) out.push(dec(i));
    i++;
  }
  return out;
}

/* ---------------------------------------------------------------- layered layout */

function layerLayout(nodes, edges, opts = {}) {
  // nodes: [{id, label, rank}] ; edges: [[child,parent]] where parent is "above"
  const padX = opts.padX ?? 26, padY = opts.padY ?? 26;
  const rowH = opts.rowH ?? 74;
  const byRank = new Map();
  let maxRank = 0;
  for (const n of nodes) {
    const r = n.rank ?? 0;
    maxRank = Math.max(maxRank, r);
    if (!byRank.has(r)) byRank.set(r, []);
    byRank.get(r).push(n);
  }
  const widest = Math.max(...[...byRank.values()].map(a => a.length), 1);
  const width = Math.max(opts.minWidth ?? 360, padX * 2 + (widest - 1) * (opts.gapX ?? 92));
  const height = padY * 2 + maxRank * rowH;
  const pos = new Map();
  for (const [r, arr] of byRank) {
    const gap = (width - padX * 2) / Math.max(arr.length, 1);
    arr.forEach((n, i) => {
      pos.set(n.id, { x: padX + gap * (i + 0.5), y: height - padY - r * rowH });
    });
  }
  return { pos, width, height };
}

function drawLayered(canvas, spec) {
  const { nodes, edges } = spec;
  const lay = layerLayout(nodes, edges, spec.layout || {});
  const svg = s('svg', { viewBox: `0 0 ${lay.width} ${lay.height}`, width: lay.width, height: lay.height, role: 'img' });
  const gEdges = s('g', { class: 'edges' });
  const gNodes = s('g', { class: 'nodes' });
  svg.appendChild(gEdges); svg.appendChild(gNodes);

  const edgeEls = [];
  for (const [a, b] of edges) {
    const pa = lay.pos.get(a), pb = lay.pos.get(b);
    if (!pa || !pb) continue;
    const line = s('line', {
      x1: pa.x, y1: pa.y, x2: pb.x, y2: pb.y,
      stroke: 'var(--ink-2)', 'stroke-width': 1.4, 'stroke-opacity': .55,
    });
    line.dataset.a = a; line.dataset.b = b;
    gEdges.appendChild(line);
    edgeEls.push(line);
  }
  const nodeEls = new Map();
  for (const n of nodes) {
    const p = lay.pos.get(n.id);
    if (!p) continue;
    const g = s('g', { transform: `translate(${p.x},${p.y})` });
    const r = n.big ? 20 : 15;
    const circle = s('circle', {
      r, fill: n.fill || 'var(--paper)', stroke: n.stroke || 'var(--accent)', 'stroke-width': 2,
    });
    g.appendChild(circle);
    g.appendChild(s('text', {
      class: 'nodelabel', 'text-anchor': 'middle', y: 4, text: n.label, fill: n.textfill || 'var(--ink)',
      'font-weight': 600,
    }));
    if (n.sub) g.appendChild(s('text', { class: 'edgelabel', 'text-anchor': 'middle', y: r + 14, text: n.sub }));
    g.dataset.id = n.id;
    gNodes.appendChild(g);
    nodeEls.set(n.id, g);
  }
  canvas.appendChild(svg);
  return { svg, nodeEls, edgeEls, lay };
}

/* ---------------------------------------------------------------- widgets */

const WIDGETS = {};

/* --- 1. interactive set builder ------------------------------------------------- */

WIDGETS.hfset = function (canvas, args) {
  let set = canon(args.set || [[]]);

  const wrap = el('div');
  const treeBox = el('div', { class: 'sb-tree' });
  const readout = el('div', { class: 'sb-readout' });
  const controls = el('div', { class: 'viz-controls' });

  function removeAt(parent, idx) { parent.splice(idx, 1); }
  function addEmpty(parent) { parent.push([]); }

  function nodeEl(node, parent, idx) {
    const row = el('div', { class: 'sb-row' });
    const full = setText(node);
    const tag = el('button', {
      class: 'sb-tag', type: 'button',
      title: full + '  ·  code ' + codeOf(node) + ' · rank ' + rankOf(node),
      text: full.length > 16 ? full.slice(0, 15) + '…' : full,
    });
    tag.addEventListener('click', () => { highlight(setText(node)); });
    row.appendChild(tag);
    if (node.length < 4) {
      const add = el('button', { class: 'sb-add', type: 'button', text: '+', title: 'add an empty set as a member' });
      add.addEventListener('click', () => { addEmpty(node); set = canon(set); draw(); });
      row.appendChild(add);
    }
    if (parent) {
      const del = el('button', { class: 'sb-add', type: 'button', text: '−', title: 'remove this member' });
      del.addEventListener('click', () => { removeAt(parent, idx); set = canon(set); draw(); });
      row.appendChild(del);
    }
    if (node.length === 0) return el('div', { class: 'sb-leaf' }, [row]);
    const box = el('div', { class: 'sb-node' }, [row]);
    node.forEach((kid, i) => box.appendChild(nodeEl(kid, node, i)));
    return box;
  }

  let hlText = null;
  function highlight(text) { hlText = text; drawGraph(); }

  const svgHold = el('div');
  function drawGraph() {
    clear(svgHold);
    const nodes = closureNodes(set).map(n => ({
      id: n.key, label: n.code === 0 ? '∅' : String(n.code), rank: n.rank,
      sub: n.rank === 0 ? '' : '', fill: n.set === set ? 'var(--accent)' : 'var(--paper)',
      textfill: n.set === set ? '#fff' : 'var(--ink)',
      big: n.set === set,
    }));
    const edges = edgesOf(set);
    drawLayered(svgHold, { nodes, edges, layout: { minWidth: 320, gapX: 84, rowH: 68 } });
  }

  function draw() {
    clear(treeBox); treeBox.appendChild(nodeEl(set, null, 0));
    clear(readout);
    const A = codeOf(set), r = rankOf(set), c = cardOf(set);
    const tower = r + 1 <= 5 ? [0, 1, 2, 4, 16, 65536][r] : null;
    readout.append(
      el('span', { html: `A(x) = <b>${A}</b> = 0b${A.toString(2) || '0'}` }),
      el('span', { html: `rank = <b>${r}</b>` }),
      el('span', { html: `|x| = <b>${c}</b>` }),
      el('span', { html: `2-tower at r = <b>${tower === null ? '2↑↑' + r : tower}</b>` }),
    );
    drawGraph();
  }

  const reset = el('button', { type: 'button', text: 'reset to ' + (args.set ? setText(canon(args.set)) : '∅') });
  reset.addEventListener('click', () => { set = canon(args.set || [[]]); draw(); });
  controls.appendChild(reset);
  controls.appendChild(el('span', { class: 'viz-note', text: 'click a member to highlight it in the graph; + adds an empty set, − removes one' }));

  const cols = el('div', { class: 'sb-cols' }, [treeBox, svgHold]);
  wrap.append(cols, readout, controls);
  canvas.appendChild(wrap);
  draw();
};

/* --- 2. code bits: two sets, bit-level operations ------------------------------- */

WIDGETS.codebits = function (canvas, args) {
  const bits = args.bits || 6;
  let S = canon(args.S || [[[]]]);       // default {∅}
  let T = canon(args.T || [[[]], [], [[]]]);  // default {∅, {∅}}

  const wrap = el('div');
  const hold = el('div');
  const controls = el('div', { class: 'viz-controls' });
  const verdict = el('div', { class: 'viz-note' });

  function bitsOf(n) { return Array.from({ length: bits }, (_, i) => (n >> i) & 1); }
  function toggleBit(which, i) {
    // flip membership of the set with code i in S or T
    const cur = which === 'S' ? S : T;
    const target = codeOf(cur);
    const next = target ^ (1 << i);
    const decoded = dec(next);
    if (which === 'S') S = canon(decoded); else T = canon(decoded);
    draw();
  }

  function row(label, n, which) {
    const g = el('div', { class: 'sb-row' });
    g.appendChild(el('span', { class: 'mono dim', text: label.padEnd(3, ' ') , style: 'min-width:2.4rem' }));
    const bitrow = el('div', { style: 'display:flex;gap:4px' });
    const bitsArr = bitsOf(n);
    for (let i = bits - 1; i >= 0; i--) {
      const b = bitsArr[i];
      const btn = el('button', {
        class: 'chip' + (b ? ' on' : ''), type: 'button', text: String(b),
        title: `bit ${i} — the set with code ${i}`,
        style: 'min-width:1.9rem;font-family:var(--mono)',
      });
      btn.addEventListener('click', () => toggleBit(which, i));
      bitrow.appendChild(btn);
    }
    g.appendChild(bitrow);
    g.appendChild(el('span', { class: 'mono', text: ' = ' + n, style: 'margin-left:.6rem;color:var(--accent)' }));
    return g;
  }

  function draw() {
    clear(hold);
    const A = codeOf(S), B = codeOf(T);
    hold.appendChild(el('div', { class: 'viz-note', text: `bit i is set exactly when some member has code i.  S = ${setText(S)}` }));
    hold.appendChild(row('S', A, 'S'));
    hold.appendChild(el('div', { class: 'viz-note', text: `T = ${setText(T)}` }));
    hold.appendChild(row('T', B, 'T'));
    hold.appendChild(row('∩', A & B, null));
    hold.appendChild(row('∪', A | B, null));
    hold.appendChild(row('△', A ^ B, null));
    hold.appendChild(row('S∖T', A & ~B, null));
    const sub = (A & B) === A;
    clear(verdict);
    verdict.innerHTML =
      `S ∩ T = <b>${setText(dec(A & B))}</b>, code ${A & B} · ` +
      `S △ T = <b>${setText(dec(A ^ B))}</b>, code ${A ^ B} · ` +
      `S ⊆ T is <b>${sub ? 'true' : 'false'}</b> because S &amp;&amp;&amp; T = ${A & B} ` +
      `${sub ? '=' : '≠'} ${A}.`;
  }

  controls.appendChild(el('span', { class: 'viz-note', text: 'click any bit to add or remove that member' }));
  const sub2 = el('div', { class: 'viz-note', html: 'The three rows below are computed, not authored: they are the library\'s <code>enc_inter</code>, <code>enc_union</code> and <code>enc_symmDiff</code> evaluated on the two codes.' });
  wrap.append(hold, verdict, controls, sub2);
  canvas.appendChild(wrap);
  draw();
};

/* --- 3. tower: rank vs code ----------------------------------------------------- */

WIDGETS.tower = function (canvas, args) {
  const wrap = el('div');
  let r = args.rank ?? 3;
  const hold = el('div');
  const controls = el('div', { class: 'viz-controls' });
  const slider = el('input', { type: 'range', min: 0, max: 5, value: r, step: 1, 'aria-label': 'rank' });
  const label = el('span', { class: 'mono' });

  const towers = [0, 1, 2, 4, 16, 65536];  // EncTower r
  function draw() {
    clear(hold);
    label.textContent = `r = ${r}`;
    const values = towers.slice(0, r + 2);
    const maxV = Math.max(...values.map(v => v + 1));
    const scale = v => Math.log2(v + 1) / Math.log2(maxV + 1);
    const W = 420, H = 210, pad = 30, bw = (W - pad * 2) / Math.max(values.length, 1);
    const svg = s('svg', { viewBox: `0 0 ${W} ${H}`, width: W, height: H, role: 'img' });
    values.forEach((v, i) => {
      const h = Math.max(3, scale(v) * (H - pad * 2.4));
      const x = pad + i * bw + bw * .15, y = H - pad - h;
      svg.appendChild(s('rect', {
        x, y, width: bw * .7, height: h, rx: 3,
        fill: i === r ? 'var(--accent)' : 'var(--paper-3)', stroke: i === r ? 'var(--accent)' : 'var(--rule)',
      }));
      svg.appendChild(s('text', { x: x + bw * .35, y: y - 6, 'text-anchor': 'middle', class: 'axlabel', text: String(v) }));
      svg.appendChild(s('text', { x: x + bw * .35, y: H - pad + 14, 'text-anchor': 'middle', class: 'axlabel', text: 'r=' + i }));
    });
    svg.appendChild(s('text', { x: pad, y: 14, class: 'axlabel', text: 'A(chain r), log-scaled height' }));
    const chain = (function build(n) { return n === 0 ? [] : [build(n - 1)]; })(r);
    const note = el('div', { class: 'viz-note', html: `chain ${r} = ${setText(chain)} — a stack ${r} deep. Its code is <b>${towers[r]}</b>, and <code>rank = log*</code> recovers ${r} from it.` });
    hold.append(svg, note);
  }
  slider.addEventListener('input', e => { r = +e.target.value; draw(); });
  controls.append(slider, label);
  wrap.append(controls, hold);
  canvas.appendChild(wrap);
  draw();
};

/* --- 4. chain vs clique: the two extremes --------------------------------------- */

WIDGETS.edgecount = function (canvas, args) {
  const wrap = el('div');
  let n = args.n ?? 3;
  let mode = args.mode || 'both';
  const hold = el('div');
  const controls = el('div', { class: 'viz-controls' });
  const slider = el('input', { type: 'range', min: 1, max: 6, value: n, step: 1, 'aria-label': 'size' });
  const label = el('span', { class: 'mono' });

  function chain(n) { return Array.from({ length: n }, (_, i) => { let x = []; for (let k = 0; k < i; k++) x = [x]; return x; }); }
  // Zermelo: 0=∅, n+1={n} -> vertical stack; width n, E = n-1
  function vNum(k) { let x = []; for (let i = 0; i < k; i++) x = [...x, x.slice ? JSON.parse(JSON.stringify(x)) : x]; return x; }
  // von Neumann n: {0,...,n-1}, each i nested -> width n, E = n(n-1)/2

  function drawOne(title, nodes, edges, extra) {
    const box = el('div');
    box.appendChild(el('div', { class: 'viz-note', html: title }));
    const lay = layerLayout(nodes, edges, { minWidth: 200, gapX: 60, rowH: 52, padY: 16 });
    const svg = s('svg', { viewBox: `0 0 ${lay.width} ${lay.height}`, width: lay.width, height: lay.height });
    for (const [a, b] of edges) {
      const pa = lay.pos.get(a), pb = lay.pos.get(b);
      if (!pa || !pb) continue;
      svg.appendChild(s('line', { x1: pa.x, y1: pa.y, x2: pb.x, y2: pb.y, stroke: 'var(--ink-2)', 'stroke-width': 1.6, 'stroke-opacity': .6 }));
    }
    for (const nd of nodes) {
      const p = lay.pos.get(nd.id); if (!p) continue;
      svg.appendChild(s('circle', { cx: p.x, cy: p.y, r: 13, fill: 'var(--paper)', stroke: 'var(--accent)', 'stroke-width': 2 }));
      svg.appendChild(s('text', { x: p.x, y: p.y + 4, 'text-anchor': 'middle', class: 'nodelabel', text: nd.label }));
    }
    box.appendChild(svg);
    box.appendChild(el('div', { class: 'viz-note', html: extra }));
    return box;
  }

  function draw() {
    clear(hold);
    label.textContent = `width = ${n + 1}`;
    const grid = el('div', { style: 'display:flex;gap:1.4rem;flex-wrap:wrap;align-items:flex-start' });

    // Zermelo chain with width n+1: nodes ∅ … chain n
    const zn = Array.from({ length: n + 1 }, (_, i) => ({ id: 'z' + i, label: i === 0 ? '∅' : 'z' + i, rank: i }));
    const ze = Array.from({ length: n }, (_, i) => ['z' + (i + 1), 'z' + i]);
    const zE = n; // E(chain r) = r, width r+1
    // von Neumann with width n+1: nodes 0..n
    const vn = Array.from({ length: n + 1 }, (_, i) => ({ id: 'v' + i, label: String(i), rank: i }));
    const ve = [];
    for (let i = 0; i <= n; i++) for (let j = 0; j < i; j++) ve.push(['v' + i, 'v' + j]);
    const vE = (n * (n + 1)) / 2;

    if (mode !== 'clique') grid.appendChild(drawOne(
      `Zermelo numeral <code>chain ${n}</code> — a stack`,
      zn, ze, `width ${n + 1}, <b>E = ${zE}</b> = width − 1 — the floor`));
    if (mode !== 'chain') grid.appendChild(drawOne(
      `von Neumann numeral <code>vNum ${n + 1}</code> — nested`,
      vn, ve, `width ${n + 1}, <b>E = ${vE}</b> = C(width, 2) — the ceiling`));

    hold.appendChild(grid);
    hold.appendChild(el('div', { class: 'viz-note', html: `The bracket <code>width − 1 ≤ E ≤ C(width,2)</code> at width ${n + 1} reads <b>${zE} ≤ E ≤ ${vE}</b>. Both ends are attained, by exactly these two pictures, and by nothing else.` }));
  }

  slider.addEventListener('input', e => { n = +e.target.value; draw(); });
  controls.append(slider, label);
  wrap.append(controls, hold);
  canvas.appendChild(wrap);
  draw();
};

/* --- 5. proofviz: one canvas, synced to the numbered steps ---------------------- */

WIDGETS.proofviz = function (canvas, args) {
  const wrap = el('div');
  const hold = el('div');
  const cap = el('div', { class: 'viz-note' });
  const controls = el('div', { class: 'viz-controls' });
  const prev = el('button', { type: 'button', text: '← step' });
  const next = el('button', { type: 'button', text: 'step →' });
  const counter = el('span', { class: 'mono dim' });

  const nodes = args.nodes || [];
  const edges = args.edges || [];
  const steps = args.steps || [];
  let i = 0;
  let drawing = null;

  function draw() {
    clear(hold);
    const st = steps[i] || {};
    const local = JSON.parse(JSON.stringify(nodes));
    const hl = new Set(st.hl || []);
    const dim = new Set(st.dim || []);
    for (const n of local) {
      if (hl.has(n.id)) { n.fill = 'var(--accent)'; n.textfill = '#fff'; n.stroke = 'var(--accent)'; }
      if (dim.has(n.id)) { n.fill = 'var(--paper-2)'; n.stroke = 'var(--rule)'; }
    }
    drawing = drawLayered(hold, { nodes: local, edges, layout: args.layout || {} });
    if (dim.size) for (const [id, g] of drawing.nodeEls) if (dim.has(id)) g.classList.add('muted');
    if (hl.size) for (const e of drawing.edgeEls) {
      if (hl.has(e.dataset.a) && hl.has(e.dataset.b)) {
        e.setAttribute('stroke', 'var(--accent)'); e.setAttribute('stroke-width', '2.6'); e.setAttribute('stroke-opacity', '1');
      }
    }
    cap.innerHTML = st.cap || '';
    counter.textContent = `${i + 1} / ${steps.length}`;
    prev.disabled = i === 0; next.disabled = i === steps.length - 1;
  }

  prev.addEventListener('click', () => { if (i > 0) { i--; draw(); } });
  next.addEventListener('click', () => { if (i < steps.length - 1) { i++; draw(); } });
  controls.append(prev, next, counter);
  wrap.append(hold, cap, controls);
  canvas.appendChild(wrap);
  draw();
  canvas._setStep = k => { i = clamp(k, 0, steps.length - 1); draw(); };
};

/* --- 6. matrix: membership matrix, powers, and zero tests ---------------------- */

WIDGETS.matrix = function (canvas, args) {
  const set = canon(args.set || [[], [[]], [[], [[]]]]);
  const nodes = closureNodes(set);
  const idx = new Map(nodes.map((n, i) => [n.key, i]));
  const N = nodes.length;
  // row = member, col = set ; membership matrix A[row][col] = 1 when row ∈ col
  let M = Array.from({ length: N }, () => Array(N).fill(0));
  for (const n of nodes) for (const kid of n.set) M[idx.get(JSON.stringify(kid))][idx.get(n.key)] = 1;

  function matmul(A, B) {
    const C = Array.from({ length: N }, () => Array(N).fill(0));
    for (let i = 0; i < N; i++) for (let k = 0; k < N; k++) if (A[i][k]) for (let j = 0; j < N; j++) C[i][j] += A[i][k] * B[k][j];
    return C;
  }
  const powers = [M.map(r => r.slice())];
  for (let k = 1; k <= N; k++) powers.push(matmul(powers[k - 1], M));

  const wrap = el('div');
  const hold = el('div');
  const controls = el('div', { class: 'viz-controls' });
  let k = 0;
  const range = el('input', { type: 'range', min: 0, max: N, value: 0, step: 1, 'aria-label': 'power' });
  const label = el('span', { class: 'mono' });

  function draw() {
    clear(hold);
    const P = powers[k];
    const cell = 30, pad = 44;
    const W = pad + N * cell + 10, H = pad + N * cell + 10;
    const svg = s('svg', { viewBox: `0 0 ${W} ${H}`, width: Math.min(W, 520), height: Math.min(H, 520) });
    const nonZero = P.some(r => r.some(v => v));
    for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) {
      const v = P[i][j];
      svg.appendChild(s('rect', {
        x: pad + j * cell, y: pad + i * cell, width: cell - 2, height: cell - 2,
        fill: v ? (k === 0 ? 'var(--accent)' : 'var(--accent)') : 'var(--paper-2)',
        'fill-opacity': v ? (k === 0 ? .9 : clamp(.25 + v / Math.max(1, Math.max(...P.flat())), .2, 1)) : 1,
        stroke: 'var(--rule)',
      }));
      if (v) svg.appendChild(s('text', {
        x: pad + j * cell + (cell - 2) / 2, y: pad + i * cell + cell / 2 + 4,
        'text-anchor': 'middle', class: 'nodelabel',
        fill: k === 0 ? '#fff' : 'var(--ink)', text: String(v),
      }));
    }
    nodes.forEach((n, i) => {
      const t = n.set.length === 0 ? '∅' : String(n.code);
      svg.appendChild(s('text', { x: pad - 8, y: pad + i * cell + cell / 2 + 4, 'text-anchor': 'end', class: 'axlabel', text: t }));
      svg.appendChild(s('text', { x: pad + i * cell + cell / 2, y: pad - 8, 'text-anchor': 'middle', class: 'axlabel', text: t }));
    });
    const note = el('div', {
      class: 'viz-note',
      html: nonZero
        ? `A<sup>${k}</sup> has <b>${P.flat().filter(v => v).reduce((a, b) => a + b, 0)}</b> non-zero entries in total — each one counts the walks of length ${k} between two vertices.`
        : `A<sup>${k}</sup> is the <b>zero matrix</b>: no walk of length ${k} exists, so the matrix is nilpotent with index ${k}.`,
    });
    hold.append(svg, note);
    label.textContent = `A^${k}${nonZero ? '' : ' = 0'}`;
  }
  range.addEventListener('input', e => { k = +e.target.value; draw(); });
  controls.append(range, label);
  wrap.append(el('div', { class: 'viz-note', html: `Rows and columns are the vertices of the closure of ${setText(set)}; entry (v, w) is 1 when v ∈ w.` }), controls, hold);
  canvas.appendChild(wrap);
  draw();
};

/* --- 7. big map: the whole site as a graph ------------------------------------- */

WIDGETS.bigmap = function (canvas) {
  const data = JSON.parse(document.getElementById('map-data').textContent);
  const themeColor = {
    sets: '#2f6f4e', codes: '#9a5b06', graphs: '#1d4ed8',
    matrices: '#6d28d9', ordinals: '#a52121', comb: '#0e7490',
  };
  const byId = new Map(data.map(d => [d.id, d]));
  // longest-path layering: a node sits one level above its dependencies
  const level = new Map();
  const visiting = new Set();
  function lv(id) {
    if (level.has(id)) return level.get(id);
    if (visiting.has(id)) return 0;
    visiting.add(id);
    const d = byId.get(id);
    let v = 0;
    for (const need of (d?.needs || [])) v = Math.max(v, lv(need) + 1);
    visiting.delete(id);
    level.set(id, v);
    return v;
  }
  data.forEach(d => lv(d.id));
  const byLevel = new Map();
  for (const d of data) {
    const l = level.get(d.id);
    if (!byLevel.has(l)) byLevel.set(l, []);
    byLevel.get(l).push(d);
  }
  const maxLevel = Math.max(...byLevel.keys());
  const widest = Math.max(...[...byLevel.values()].map(a => a.length), 1);
  const W = Math.max(1500, widest * 120), H = 1200;
  const pos = new Map();
  for (const [l, arr] of byLevel) {
    arr.sort((a, b) => a.label.localeCompare(b.label));
    arr.forEach((d, i) => {
      pos.set(d.id, { x: 60 + (W - 120) * (i + .5) / arr.length, y: H - 70 - l * (H - 140) / Math.max(maxLevel, 1) });
    });
  }

  const svg = s('svg', { viewBox: `0 0 ${W} ${H}`, width: '100%', height: '100%',
                         preserveAspectRatio: 'xMidYMid meet' });
  const g = s('g');
  svg.appendChild(g);
  const edgeEls = [];
  for (const d of data) for (const need of (d.needs || [])) {
    const a = pos.get(d.id), b = pos.get(need);
    if (!a || !b) continue;
    const line = s('line', { x1: a.x, y1: a.y, x2: b.x, y2: b.y, stroke: '#cdc8b8', 'stroke-width': 1,
                             'stroke-opacity': .7 });
    line.dataset.from = d.id; line.dataset.to = need;
    g.appendChild(line); edgeEls.push(line);
  }
  const nodeEls = new Map();
  // labels alternate above/below/above-far to keep a crowded level readable
  const offsets = byLevel;
  for (const d of data) {
    const p = pos.get(d.id);
    const isT = d.kind === 'theorem';
    const node = s('g', { transform: `translate(${p.x},${p.y})`, style: 'cursor:pointer' });
    node.appendChild(s('circle', {
      r: isT ? 6.5 : 5.2, fill: isT ? '#1b1b18' : '#fff',
      stroke: themeColor[d.theme] || '#555', 'stroke-width': 2,
    }));
    const arr = byLevel.get(level.get(d.id)) || [];
    const k = arr.findIndex(x => x.id === d.id);
    const dy = k % 3 === 0 ? 17 : k % 3 === 1 ? 30 : -9;
    const label = d.label.length > 30 ? d.label.slice(0, 28) + '…' : d.label;
    const t = s('text', {
      x: 0, y: dy, 'text-anchor': 'middle', class: 'nodelabel',
      'font-size': isT ? 10 : 9, fill: isT ? '#1b1b18' : '#43423c',
      text: label,
    });
    node.appendChild(t);
    const title = s('title', {}, [d.label + (isT ? ' (theorem)' : ' (concept)')]);
    node.appendChild(title);
    node.dataset.id = d.id; node.dataset.url = d.url; node.dataset.theme = d.theme;
    g.appendChild(node); nodeEls.set(d.id, node);
    node.addEventListener('mouseenter', () => focusNode(d.id));
    node.addEventListener('mouseleave', () => focusNode(null));
    node.addEventListener('click', () => { location.href = d.url; });
  }

  function focusNode(id) {
    for (const [, n] of nodeEls) n.classList.remove('muted');
    for (const e of edgeEls) e.setAttribute('stroke', '#c9c4b4');
    if (!id) return;
    const keep = new Set([id]);
    for (const e of edgeEls) {
      if (e.dataset.from === id || e.dataset.to === id) {
        e.setAttribute('stroke', '#1b1b18');
        keep.add(e.dataset.from); keep.add(e.dataset.to);
      }
    }
    for (const [k, n] of nodeEls) if (!keep.has(k)) n.classList.add('muted');
  }

  // pan + zoom
  let scale = 1, tx = 0, ty = 0, dragging = false, last = null;
  function apply() { g.setAttribute('transform', `translate(${tx},${ty}) scale(${scale})`); }
  canvas.appendChild(svg);
  apply();
  canvas.addEventListener('wheel', e => {
    e.preventDefault();
    scale = clamp(scale * (e.deltaY < 0 ? 1.1 : 0.9), .35, 3);
    apply();
  }, { passive: false });
  canvas.addEventListener('pointerdown', e => { dragging = true; last = [e.clientX, e.clientY]; });
  window.addEventListener('pointerup', () => { dragging = false; });
  canvas.addEventListener('pointermove', e => {
    if (!dragging || !last) return;
    tx += e.clientX - last[0]; ty += e.clientY - last[1];
    last = [e.clientX, e.clientY]; apply();
  });

  // zoom controls: + / − / reset, so a crowded level can be read up close
  const zoomBar = el('div', { class: 'viz-controls', style: 'position:absolute;top:.6rem;right:.8rem;z-index:2;margin:0' });
  const mk = (label, fn) => { const b = el('button', { type: 'button', text: label }); b.addEventListener('click', fn); return b; };
  zoomBar.append(
    mk('+', () => { scale = clamp(scale * 1.25, .35, 4); apply(); }),
    mk('−', () => { scale = clamp(scale / 1.25, .35, 4); apply(); }),
    mk('reset', () => { scale = 1; tx = 0; ty = 0; apply(); }),
  );
  canvas.appendChild(zoomBar);

  // theme filter chips + ?theme= parameter
  const chips = document.getElementById('mapchips');
  const themes = [...new Set(data.map(d => d.theme))];
  const wanted = new Set((new URLSearchParams(location.search).get('theme') || '').split(',').filter(Boolean));
  function applyFilter(on) {
    for (const [id, n] of nodeEls) {
      const th = n.dataset.theme;
      n.style.display = (on.size === 0 || on.has(th)) ? '' : 'none';
    }
    for (const e of edgeEls) {
      const a = byId.get(e.dataset.from), b = byId.get(e.dataset.to);
      const show = on.size === 0 || (on.has(a?.theme) && on.has(b?.theme));
      e.style.display = show ? '' : 'none';
    }
  }
  if (chips) {
    for (const th of themes) {
      const b = el('button', { class: 'chip' + (wanted.has(th) ? ' on' : ''), type: 'button', text: th });
      b.addEventListener('click', () => {
        if (wanted.has(th)) wanted.delete(th); else wanted.add(th);
        b.classList.toggle('on');
        applyFilter(wanted);
      });
      chips.appendChild(b);
    }
    applyFilter(wanted);
  }
};

/* ---------------------------------------------------------------- boot */

function boot() {
  for (const fig of document.querySelectorAll('figure.viz[data-viz]')) {
    const name = fig.dataset.viz;
    const canvas = fig.querySelector('.viz-canvas');
    if (!canvas || !WIDGETS[name]) continue;
    let args = {};
    try { args = JSON.parse(fig.dataset.args || '{}'); } catch (e) { args = {}; }
    try { WIDGETS[name](canvas, args); } catch (err) {
      canvas.appendChild(el('p', { class: 'viz-note', text: 'diagram unavailable: ' + err.message }));
      console.error(name, err);
    }
  }

  // link each numbered proof step to the proofviz above it (same section)
  for (const section of document.querySelectorAll('.walkthrough')) {
    const viz = section.querySelector('figure.viz[data-viz="proofviz"]');
    if (!viz) continue;
    const canvas = viz.querySelector('.viz-canvas');
    const steps = [...section.querySelectorAll('.stepper > .step')];
    steps.forEach((step, i) => {
      step.style.cursor = 'pointer';
      step.addEventListener('click', ev => {
        if (ev.target.closest('a,button,figure')) return;
        if (canvas && canvas._setStep) canvas._setStep(i);
        steps.forEach(s2 => s2.classList.remove('current'));
        step.classList.add('current');
      });
      const badge = el('span', { class: 'stepjump', text: 'show in diagram' });
      step.querySelector('.stepbody h3')?.append(' ', badge);
    });
  }
}

if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot);
else boot();
