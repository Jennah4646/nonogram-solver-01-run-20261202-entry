// Nonogram solver — "beliefs first, search never".
//
// One program answers a whole set of nonogram instances (puzzle.txt per
// instance under /input/<id>/, answers as /output/<id>/solution.txt).
// Every puzzle is a planted random grid, kept only when line solving alone
// cannot finish it, so a solver must search. Any grid satisfying every clue
// counts.
//
// Method (three phases, all deterministic by work — no wall clock, no
// randomness, so two executions write the same bytes):
//   Phase A — BP decimation. Belief propagation (cavity-corrected messages,
//   warm-started, 25 rounds cold then 5 warm) polarizes most cells to
//   >=0.99 certainty. Fix them in batches of <=40 most-certain cells,
//   re-running BP after each batch, with exact line propagation after each
//   fix. Snapshots of the decided set are kept at batches 5/10/20/30.
//   Phase B — on contradiction (BP made >=2 errors: no single-cell flip can
//   repair it), depth-first search from a snapshot, with probing as the
//   settle step: every unknown cell is tried both ways; a value that
//   contradicts is ruled out, and cells both trials agree on are fixed.
//   Branching picks the first unknown cell of the line with the fewest
//   unknown cells. K-ladder over snapshots 10, 20, 5, 30.
//   Phase C — fallback: the current grid with unknowns emptied, so every
//   instance is always answered in the stated format.
//
// Line solving is an exact DP over placements (forward/backward counts with
// unit weights give exact placement counts; the deduce step marks cells
// fixed in every placement). Propagation is incremental: only lines dirtied
// by a changed cell are re-solved. All work is capped by counters (line
// solves), never by the clock, so the 60 s wall is budgeted by work.
//
// Written for the make.fun nonogram-solver-01-run-20261202 bounty.
// Node 22, stdlib only (node:fs, node:path), no network.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;

// Work accounting: every line solve (deduce DP or weighted DP) counts one
// unit. The whole set is budgeted in these units, never in wall time.
let lineSolves = 0;
let wLineSolves = 0;
const workTotal = () => lineSolves + wLineSolves;
// ~700k units is roughly 30 s at the measured ~45 us per unit, leaving a
// wide margin under the 60 s wall for the whole 10-instance set.
const GLOBAL_WORK_CAP = 700000;

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ---- scratch buffers (reused across calls; sized to the largest line) ----
let SB = null;
function scratch(L, k) {
  const n = (k + 1) * (L + 2);
  if (!SB || SB.L < L || SB.K < k) {
    SB = {
      L, K: k,
      fwd: new Float64Array(n), fwdOk: new Uint8Array(n),
      bwd: new Float64Array(n), bwdOk: new Uint8Array(n),
      preE: new Int32Array(L + 1), preF: new Int32Array(L + 1),
      deduce: new Int8Array(L), canEmpty: new Uint8Array(L),
      fillMark: new Int32Array(L + 1), marg: new Float64Array(L),
    };
  }
  return SB;
}

// Deduce-only line solve with UNIT weights, so the forward/backward counts
// are exact placement counts. Returns null on contradiction, else
// {deduce (scratch view — consume before the next call), count}.
function solveLineD(line, clue) {
  lineSolves++;
  const L = line.length, k = clue.length;
  const s = scratch(L, k);
  const W = L + 1, W2 = L + 2;
  const { fwd, fwdOk, bwd, bwdOk, preE, preF } = s;
  for (let i = 0; i < L; i++) {
    preE[i + 1] = preE[i] + (line[i] === E ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => preE[b] - preE[a] === 0;
  const noF = (a, b) => preF[b] - preF[a] === 0;
  const weAt = (i) => (line[i] === F ? 0 : 1);
  for (let i = 0; i <= L; i++) { fwd[i] = noF(0, i) ? 1 : 0; fwdOk[i] = fwd[i] > 0 ? 1 : 0; }
  for (let j = 1; j <= k; j++) { fwd[j * W] = 0; fwdOk[j * W] = 0; }
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let c = 0;
      if (line[i - 1] !== F) c += fwd[j * W + i - 1] * weAt(i - 1);
      const s0 = i - len;
      if (s0 >= 0 && noE(s0, i)) {
        if (j === 1) c += fwd[s0];
        else if (s0 >= 1 && line[s0 - 1] !== F) c += fwd[(j - 1) * W + s0 - 1] * weAt(s0 - 1);
      }
      fwd[j * W + i] = c; fwdOk[j * W + i] = c > 0 ? 1 : 0;
    }
  }
  const total = fwd[k * W + L];
  if (total === 0) return null;
  for (let i = 0; i <= L; i++) { bwd[k * W2 + i] = noF(i, L) ? 1 : 0; bwdOk[k * W2 + i] = bwd[k * W2 + i] > 0 ? 1 : 0; }
  for (let j = 0; j < k; j++) { bwd[j * W2 + L] = 0; bwdOk[j * W2 + L] = 0; }
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let c = 0;
      if (line[i] !== F) c += bwd[j * W2 + i + 1] * weAt(i);
      const e = i + len;
      if (e <= L && noE(i, e)) {
        if (j === k - 1) c += bwd[k * W2 + e];
        else if (e < L && line[e] !== F) c += bwd[(j + 1) * W2 + e + 1] * weAt(e);
      }
      bwd[j * W2 + i] = c; bwdOk[j * W2 + i] = c > 0 ? 1 : 0;
    }
  }
  const deduce = s.deduce, canEmpty = s.canEmpty, fillMark = s.fillMark;
  for (let c = 0; c < L; c++) { deduce[c] = U; canEmpty[c] = 0; fillMark[c] = 0; }
  fillMark[L] = 0;
  for (let c = 0; c < L; c++) {
    if (line[c] === F) { deduce[c] = F; continue; }
    if (line[c] === E) { deduce[c] = E; continue; }
    let ce = false;
    for (let j = 0; j <= k; j++) {
      if (fwdOk[j * W + c] && bwdOk[j * W2 + c + 1]) { ce = true; break; }
    }
    canEmpty[c] = ce ? 1 : 0;
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let st = 0; st + len <= L; st++) {
      if (!noE(st, st + len)) continue;
      const left = j === 0 ? fwd[st] > 0 : st >= 1 && line[st - 1] !== F && fwd[j * W + st - 1] > 0;
      if (!left) continue;
      const e = st + len;
      const right = j === k - 1 ? bwd[k * W2 + e] > 0 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] > 0;
      if (!right) continue;
      fillMark[st]++; fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const canF = run > 0, canE = canEmpty[c] === 1;
    if (line[c] !== F && line[c] !== E) {
      if (!canF && !canE) return null;
      if (canF && !canE) deduce[c] = F;
      else if (!canF && canE) deduce[c] = E;
    }
  }
  return { deduce, count: total };
}

// Weighted line solve (same DP, belief weights): returns null on
// contradiction, else {deduce, count, marg} — used only for BP marginals.
// Zero weights are clipped to 1 in the prefix products and decided by the
// zero-counts alone, so a forced cell never poisons a ratio to 0/0 = NaN.
function solveLineW(line, clue, w) {
  wLineSolves++;
  const L = line.length, k = clue.length;
  const s = scratch(L, k);
  const W = L + 1, W2 = L + 2;
  const { fwd, fwdOk, bwd, bwdOk, preE, preF } = s;
  for (let i = 0; i < L; i++) {
    preE[i + 1] = preE[i] + (line[i] === E ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => preE[b] - preE[a] === 0;
  const noF = (a, b) => preF[b] - preF[a] === 0;
  const pwF = new Float64Array(L + 1), pwE = new Float64Array(L + 1);
  const pzF = new Int32Array(L + 1), pzE = new Int32Array(L + 1);
  pwF[0] = 1; pwE[0] = 1;
  for (let i = 0; i < L; i++) {
    let wf, we;
    if (line[i] === F) { wf = 1; we = 0; }
    else if (line[i] === E) { wf = 0; we = 1; }
    else if (w) { wf = w[i]; we = 1 - w[i]; }
    else { wf = 0.5; we = 0.5; }
    pwF[i + 1] = pwF[i] * (wf === 0 ? 1 : wf);
    pwE[i + 1] = pwE[i] * (we === 0 ? 1 : we);
    pzF[i + 1] = pzF[i] + (wf === 0 ? 1 : 0);
    pzE[i + 1] = pzE[i] + (we === 0 ? 1 : 0);
  }
  const blockW = (a, b) => (pzF[b] - pzF[a] > 0 ? 0 : pwF[b] / pwF[a]);
  const emptyW = (a, b) => (pzE[b] - pzE[a] > 0 ? 0 : pwE[b] / pwE[a]);
  for (let i = 0; i <= L; i++) { fwd[i] = noF(0, i) ? emptyW(0, i) : 0; fwdOk[i] = fwd[i] > 0 ? 1 : 0; }
  for (let j = 1; j <= k; j++) { fwd[j * W] = 0; fwdOk[j * W] = 0; }
  const weAt = (i) => (line[i] === F ? 0 : line[i] === E ? 1 : w ? 1 - w[i] : 0.5);
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let c = 0;
      if (line[i - 1] !== F) c += fwd[j * W + i - 1] * weAt(i - 1);
      const s0 = i - len;
      if (s0 >= 0 && noE(s0, i)) {
        const bw = blockW(s0, i);
        if (bw > 0) {
          if (j === 1) c += fwd[s0] * bw;
          else if (s0 >= 1 && line[s0 - 1] !== F) c += fwd[(j - 1) * W + s0 - 1] * weAt(s0 - 1) * bw;
        }
      }
      fwd[j * W + i] = c; fwdOk[j * W + i] = c > 0 ? 1 : 0;
    }
  }
  const total = fwd[k * W + L];
  if (total === 0) return null;
  for (let i = 0; i <= L; i++) { bwd[k * W2 + i] = noF(i, L) ? emptyW(i, L) : 0; bwdOk[k * W2 + i] = bwd[k * W2 + i] > 0 ? 1 : 0; }
  for (let j = 0; j < k; j++) { bwd[j * W2 + L] = 0; bwdOk[j * W2 + L] = 0; }
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let c = 0;
      if (line[i] !== F) c += bwd[j * W2 + i + 1] * weAt(i);
      const e = i + len;
      if (e <= L && noE(i, e)) {
        const bw = blockW(i, e);
        if (bw > 0) {
          if (j === k - 1) c += bwd[k * W2 + e] * bw;
          else if (e < L && line[e] !== F) c += bwd[(j + 1) * W2 + e + 1] * weAt(e) * bw;
        }
      }
      bwd[j * W2 + i] = c; bwdOk[j * W2 + i] = c > 0 ? 1 : 0;
    }
  }
  const deduce = s.deduce, canEmpty = s.canEmpty, fillMark = s.fillMark, marg = s.marg;
  for (let c = 0; c < L; c++) { deduce[c] = U; canEmpty[c] = 0; fillMark[c] = 0; }
  fillMark[L] = 0;
  for (let c = 0; c < L; c++) {
    if (line[c] === F) { deduce[c] = F; marg[c] = 1; continue; }
    if (line[c] === E) { deduce[c] = E; marg[c] = 0; continue; }
    let ce = false;
    for (let j = 0; j <= k; j++) {
      if (fwdOk[j * W + c] && bwdOk[j * W2 + c + 1]) { ce = true; break; }
    }
    canEmpty[c] = ce ? 1 : 0;
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let st = 0; st + len <= L; st++) {
      if (!noE(st, st + len)) continue;
      const left = j === 0 ? fwd[st] > 0 : st >= 1 && line[st - 1] !== F && fwd[j * W + st - 1] > 0;
      if (!left) continue;
      const e = st + len;
      const right = j === k - 1 ? bwd[k * W2 + e] > 0 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] > 0;
      if (!right) continue;
      fillMark[st]++; fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const canF = run > 0, canE = canEmpty[c] === 1;
    if (line[c] !== F && line[c] !== E) {
      if (!canF && !canE) return null;
      if (canF && !canE) deduce[c] = F;
      else if (!canF && canE) deduce[c] = E;
    }
  }
  for (let c = 0; c < L; c++) {
    if (line[c] === F) { marg[c] = 1; continue; }
    if (line[c] === E) { marg[c] = 0; continue; }
    let fc = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let st = Math.max(0, c - len + 1); st <= Math.min(c, L - len); st++) {
        const e = st + len;
        if (!noE(st, e)) continue;
        const bw = blockW(st, e);
        if (bw === 0) continue;
        let left = 0, right = 0;
        if (j === 0) left = fwd[st];
        else if (st >= 1 && line[st - 1] !== F) left = fwd[j * W + st - 1] * weAt(st - 1);
        if (!left) continue;
        if (j === k - 1) right = bwd[k * W2 + e];
        else if (e < L && line[e] !== F) right = bwd[(j + 1) * W2 + e + 1] * weAt(e);
        if (!right) continue;
        fc += left * bw * right;
      }
    }
    marg[c] = total > 0 ? fc / total : 0;
  }
  return { deduce: deduce.slice(), count: total, marg: marg.slice() };
}

// Incremental propagation: only lines dirtied by a changed cell are
// re-solved. counts.row/col keep exact placement counts (valid until the
// line's known cells change, which re-solves it). seeds: changed cell
// indices (null = all lines, root call). out.bad reports the contradicted
// line, if any. Returns 'contradiction' | 'stuck' | 'solved'.
function propagate(p, grid, counts, seeds, out) {
  const { width: W, height: H } = p;
  const rq = [], cq = [];
  let rh = 0, ch = 0;
  const inR = new Uint8Array(H), inC = new Uint8Array(W);
  const pushR = (y) => { if (!inR[y]) { inR[y] = 1; rq.push(y); } };
  const pushC = (x) => { if (!inC[x]) { inC[x] = 1; cq.push(x); } };
  if (!seeds) { for (let y = 0; y < H; y++) pushR(y); for (let x = 0; x < W; x++) pushC(x); }
  else for (const idx of seeds) { pushR((idx / W) | 0); pushC(idx % W); }
  const rowBuf = new Int8Array(W), colBuf = new Int8Array(H);
  while (rh < rq.length || ch < cq.length) {
    while (rh < rq.length) {
      const y = rq[rh++]; inR[y] = 0;
      for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
      const r = solveLineD(rowBuf, p.rows[y]);
      if (!r) { if (out) out.bad = { isRow: true, idx: y }; return 'contradiction'; }
      counts.row[y] = r.count;
      for (let x = 0; x < W; x++) {
        const d = r.deduce[x];
        if (d !== U && d !== rowBuf[x]) { grid[y * W + x] = d; pushC(x); }
      }
    }
    while (ch < cq.length) {
      const x = cq[ch++]; inC[x] = 0;
      for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
      const r = solveLineD(colBuf, p.cols[x]);
      if (!r) { if (out) out.bad = { isRow: false, idx: x }; return 'contradiction'; }
      counts.col[x] = r.count;
      for (let y = 0; y < H; y++) {
        const d = r.deduce[y];
        if (d !== U && d !== colBuf[y]) { grid[y * W + x] = d; pushR(y); }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
  return 'solved';
}

// BP beliefs (cavity-corrected, damped, warm-started from ctx messages).
// The cavity correction stops the naive echo chamber: a line's message to a
// cell discounts what that cell already told the line.
const clip = (v) => Math.min(0.999, Math.max(0.001, v));
const cavity = (m, w) => { const a = m * (1 - w), b = (1 - m) * w; return a + b > 0 ? a / (a + b) : 0.5; };
function bpBeliefs(p, grid, ctx, rounds) {
  const { width: W, height: H } = p;
  const N = W * H;
  if (!ctx.rowMsg) { ctx.rowMsg = new Float64Array(N).fill(0.5); ctx.colMsg = new Float64Array(N).fill(0.5); }
  let rowMsg = ctx.rowMsg, colMsg = ctx.colMsg;
  const rowBuf = new Int8Array(W), colBuf = new Int8Array(H);
  const wRow = new Float64Array(W), wCol = new Float64Array(H);
  for (let round = 0; round < rounds; round++) {
    const newRowMsg = new Float64Array(N);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) { rowBuf[x] = grid[y * W + x]; wRow[x] = clip(colMsg[y * W + x]); }
      const r = solveLineW(rowBuf, p.rows[y], wRow);
      if (!r) return null;
      for (let x = 0; x < W; x++) newRowMsg[y * W + x] = 0.5 * rowMsg[y * W + x] + 0.5 * clip(cavity(r.marg[x], wRow[x]));
    }
    const newColMsg = new Float64Array(N);
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) { colBuf[y] = grid[y * W + x]; wCol[y] = clip(newRowMsg[y * W + x]); }
      const r = solveLineW(colBuf, p.cols[x], wCol);
      if (!r) return null;
      for (let y = 0; y < H; y++) newColMsg[y * W + x] = 0.5 * colMsg[y * W + x] + 0.5 * clip(cavity(r.marg[y], wCol[y]));
    }
    rowMsg = newRowMsg; colMsg = newColMsg;
  }
  ctx.rowMsg = rowMsg; ctx.colMsg = colMsg;
  const bel = new Float64Array(N);
  for (let i = 0; i < N; i++) {
    if (grid[i] !== U) { bel[i] = grid[i] === F ? 1 : 0; continue; }
    const a = rowMsg[i] * colMsg[i], b = (1 - rowMsg[i]) * (1 - colMsg[i]);
    bel[i] = a + b > 0 ? a / (a + b) : 0.5;
  }
  return bel;
}

// Trial: copy the grid, set one cell, propagate from that cell's row/col.
function trial(p, grid, counts, cell, value) {
  const g = grid.slice();
  g[cell] = value;
  const c = { row: counts.row.slice(), col: counts.col.slice() };
  const st = propagate(p, g, c, [cell]);
  return { grid: g, counts: c, status: st };
}

// Probing: line-solve, then try every unknown cell both ways. A value that
// contradicts is ruled out (the other is set); cells both trials agree on
// are set. Repeats until a full pass moves nothing. Works in place on
// state {grid, counts}; returns {status, counts}. `budget` is the remaining
// line-solve allowance for this call.
function probe(p, state, budget) {
  const { width: W, height: H } = p;
  const N = W * H;
  const workStart = lineSolves;
  let grid = state.grid;
  let counts = state.counts;
  let r = propagate(p, grid, counts, null);
  if (r !== 'stuck') return { status: r, counts };
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < N; cell++) {
      if (grid[cell] !== U) continue;
      if (lineSolves - workStart > budget) return { status: 'stuck', counts };
      const a = trial(p, grid, counts, cell, F);
      if (a.status === 'solved') { state.grid = a.grid; return { status: 'solved', counts: a.counts }; }
      const b = trial(p, grid, counts, cell, E);
      if (lineSolves - workStart > budget) return { status: 'stuck', counts };
      if (b.status === 'solved' && a.status === 'contradiction') { state.grid = b.grid; return { status: 'solved', counts: b.counts }; }
      if (a.status === 'contradiction' && b.status === 'contradiction') return { status: 'contradiction', counts };
      let changed = false;
      if (a.status === 'contradiction') { grid = b.grid; counts = b.counts; state.grid = grid; changed = true; }
      else if (b.status === 'contradiction') { grid = a.grid; counts = a.counts; state.grid = grid; changed = true; }
      else {
        for (let i = 0; i < N; i++) {
          if (grid[i] === U && a.grid[i] !== U && a.grid[i] === b.grid[i]) { grid[i] = a.grid[i]; changed = true; }
        }
        if (changed) {
          r = propagate(p, grid, counts, null);
          if (r !== 'stuck') return { status: r, counts };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', counts };
}

// Branch cell: the first unknown cell of the line with the fewest unknown
// cells (rows scanned first, then columns; ties keep the earliest line).
function branchCell(p, grid) {
  const { width: W, height: H } = p;
  let best = -1, bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  return best;
}

// Depth-first search with probing as the settle step. Returns the solved grid
// or null. `budget` is in line-solve work units; `state.exhausted` is set
// when the budget runs out. Depth is capped so a pathological puzzle cannot
// overflow the stack.
function dfsSearch(p, startGrid, budget, state) {
  const { width: W, height: H } = p;
  const workStart = lineSolves;
  const MAX_DEPTH = 1500;
  const visit = (grid, counts, depth) => {
    if (depth > MAX_DEPTH || lineSolves - workStart > budget) { state.exhausted = true; return null; }
    const st = { grid, counts };
    const pr = probe(p, st, budget - (lineSolves - workStart));
    grid = st.grid; counts = pr.counts;
    if (lineSolves - workStart > budget) { state.exhausted = true; return null; }
    if (pr.status === 'contradiction') return null;
    if (pr.status === 'solved') return grid;
    const cell = branchCell(p, grid);
    if (cell < 0) return null;
    for (const v of [F, E]) {
      const g2 = grid.slice();
      g2[cell] = v;
      const c2 = { row: counts.row.slice(), col: counts.col.slice() };
      const r = visit(g2, c2, depth + 1);
      if (r) return r;
      if (state.exhausted) return null;
    }
    return null;
  };
  const counts = { row: new Float64Array(H), col: new Float64Array(W) };
  return visit(startGrid.slice(), counts, 0);
}

function verify(p, grid) {
  const clueOf = (cells) => {
    const out = []; let run = 0;
    for (const c of cells) { if (c === F) run++; else if (run) { out.push(run); run = 0; } }
    if (run) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < p.height; y++) {
    const row = []; for (let x = 0; x < p.width; x++) row.push(grid[y * p.width + x]);
    if (!same(clueOf(row), p.rows[y])) return false;
  }
  for (let x = 0; x < p.width; x++) {
    const col = []; for (let y = 0; y < p.height; y++) col.push(grid[y * p.width + x]);
    if (!same(clueOf(col), p.cols[x])) return false;
  }
  return true;
}

function gridToText(p, grid) {
  const { width: W, height: H } = p;
  const lines = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === F ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

// Hybrid solver for one puzzle.
// Phase A: BP decimation to the end (snapshots at batches 5/10/20/30).
// Phase B: on contradiction, DFS search from snapshots (K-ladder 10/20/5/30).
// Phase C: fallback grid (current cells, unknowns emptied) — always
// format-valid, so the instance is answered whatever happens.
function solvePuzzle(p) {
  const { width: W, height: H } = p;
  const N = W * H;
  const BATCH = 40;
  const CERT = 0.99;
  const grid = new Int8Array(N);
  const decided = new Int8Array(N);
  const counts = { row: new Float64Array(H), col: new Float64Array(W) };
  const ctx = { rowMsg: null, colMsg: null, bpCalls: 0 };
  const snapshots = {};
  const SNAP_AT = [5, 10, 15, 20, 30];
  let seeds = null, batches = 0, bpCalls = 0;
  let status = 'stuck';
  while (batches < 300 && bpCalls < 150 && workTotal() < GLOBAL_WORK_CAP) {
    const st = propagate(p, grid, counts, seeds);
    seeds = null;
    if (st !== 'stuck') { status = st; break; }
    const bel = bpBeliefs(p, grid, ctx, bpCalls === 0 ? 25 : 5);
    bpCalls++;
    if (!bel) { status = 'contradiction'; break; }
    const cands = [];
    for (let i = 0; i < N; i++) {
      if (grid[i] !== U) continue;
      cands.push({ idx: i, val: bel[i] >= 0.5 ? F : E, cert: Math.abs(bel[i] - 0.5) + 0.5 });
    }
    if (!cands.length) { status = 'stuck'; break; }
    cands.sort((a, b) => b.cert - a.cert || a.idx - b.idx);
    let batch = cands.filter((c) => c.cert >= CERT).slice(0, BATCH);
    if (!batch.length) batch = cands.slice(0, 1);
    for (const c of batch) { grid[c.idx] = c.val; decided[c.idx] = c.val; }
    batches++;
    if (SNAP_AT.includes(batches)) snapshots[batches] = decided.slice();
    seeds = batch.map((c) => c.idx);
  }
  if (status === 'solved' && verify(p, grid)) return grid;
  // Phase B: search from snapshots. Each K gets its own work budget (an
  // exhausted K must not starve the next one: a larger K means a smaller
  // search tree, so it can succeed where a smaller K ran out of budget).
  // Total Phase-B work is capped so later puzzles keep their share.
  const order = [10, 20, 30, 15, 5];
  const PHASE_B_CAP = 300000;
  let phaseBWork = 0;
  for (const K of order) {
    if (!snapshots[K]) continue;
    if (phaseBWork >= PHASE_B_CAP) break;
    const remaining = GLOBAL_WORK_CAP - workTotal();
    if (remaining < 120000) break; // keep a reserve for later puzzles
    const budget = Math.min(100000, PHASE_B_CAP - phaseBWork, Math.floor(remaining / 2));
    if (budget < 20000) break;
    const state = { exhausted: false };
    const before = lineSolves;
    const res = dfsSearch(p, snapshots[K], budget, state);
    phaseBWork += (lineSolves - before);
    if (res && verify(p, res)) return res;
    // Unsat (not exhausted) or exhausted: try the next K in the ladder.
  }
  // Phase C: fallback — decided/propagated cells kept, unknowns emptied.
  const fallback = new Int8Array(N);
  for (let i = 0; i < N; i++) fallback[i] = grid[i] !== U ? grid[i] : E;
  return fallback;
}

// ---- entrypoint: solve every instance in /input, write /output ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const puzzles = [];
for (const id of ids) {
  try {
    const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
    const p = parsePuzzle(text);
    puzzles.push({ id, p });
  } catch { /* not an instance directory; skip */ }
}
// Smallest first: they solve in milliseconds and leave the work budget for
// the big ones, where it matters.
puzzles.sort((a, b) => (a.p.width * a.p.height - b.p.width * b.p.height) || (a.id < b.id ? -1 : 1));
for (const { id, p } of puzzles) {
  const grid = solvePuzzle(p);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridToText(p, grid));
}
