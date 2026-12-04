// main.ts — nonogram solver, v6-gap fresh clean re-author.
// Written from scratch via the write tool from RE_AUTHOR_SPEC.md (prose only).
// I have NOT read any solver implementation. Every line here first appears
// in one of my write/edit calls in this session.
// Node 22+, stdlib only (node:fs, node:path). Deterministic by work counters:
// no Date.now(), no Math.random(), no wall-clock cutoffs.
import fs from 'node:fs';
import path from 'node:path';

// ---------------------------------------------------------------------------
// Types and constants
// ---------------------------------------------------------------------------
export const U = 0; // unknown
export const F = 1; // filled
export const E = 2; // empty

export interface Puzzle {
  id: string;
  W: number;
  H: number;
  rows: number[][]; // H row clues
  cols: number[][]; // W column clues
}

export interface LineResult {
  deduced: number[]; // per-cell U/F/E after deduction (U = not forced)
  count: number; // number of placements (0 = contradiction)
}

// Work counter: one work unit per line solve (exact or weighted).
// Module-level, reset per set by the driver. Deterministic.
export const work = { used: 0 };
export function resetWork(): void { work.used = 0; }

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------
export function parsePuzzleText(id: string, text: string): Puzzle {
  const lines = text.trim().split('\n').map(s => s.trim()).filter(s => s.length > 0);
  const [W, H] = lines[0].split(/\s+/).map(Number);
  const rows: number[][] = [];
  for (let i = 0; i < H; i++) {
    const t = lines[1 + i];
    rows.push(t === '0' ? [] : t.split(/\s+/).map(Number));
  }
  const cols: number[][] = [];
  for (let j = 0; j < W; j++) {
    const t = lines[1 + H + j];
    cols.push(t === '0' ? [] : t.split(/\s+/).map(Number));
  }
  return { id, W, H, rows, cols };
}

export function parsePuzzleFile(id: string, file: string): Puzzle {
  return parsePuzzleText(id, fs.readFileSync(file, 'utf8'));
}

// ---------------------------------------------------------------------------
// Component 1 — exact line solver (deduce)
// Forward/backward DP over clue blocks; forced cells via placement weights.
// ---------------------------------------------------------------------------
export function deduceLine(line: number[], clue: number[]): LineResult | null {
  work.used += 1;
  const L = line.length;
  const k = clue.length;
  // fwd[j][i]: ways to place first j blocks in first i cells.
  const fwd: number[][] = [];
  for (let j = 0; j <= k; j++) fwd.push(new Array<number>(L + 1).fill(0));
  fwd[0][0] = 1;
  for (let i = 1; i <= L; i++) fwd[0][i] = line[i - 1] !== F ? fwd[0][i - 1] : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let v = 0;
      // Leave cell i-1 empty.
      if (line[i - 1] !== F) v += fwd[j][i - 1];
      // End block j at cell i (block occupies [i-len, i)).
      const s = i - len;
      if (s >= 0) {
        let ok = true;
        for (let c = s; c < i; c++) { if (line[c] === E) { ok = false; break; } }
        if (ok) {
          if (s === 0) v += fwd[j - 1][0];
          else if (line[s - 1] !== F) v += fwd[j - 1][s - 1];
        }
      }
      fwd[j][i] = v;
    }
  }
  const total = fwd[k][L];
  if (total === 0) return null;
  // bwd[j][i]: ways to place blocks j..k-1 in cells [i, L).
  const bwd: number[][] = [];
  for (let j = 0; j <= k; j++) bwd.push(new Array<number>(L + 1).fill(0));
  bwd[k][L] = 1;
  for (let i = L - 1; i >= 0; i--) bwd[k][i] = line[i] !== F ? bwd[k][i + 1] : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let v = 0;
      // Leave cell i empty.
      if (line[i] !== F) v += bwd[j][i + 1];
      // Start block j at cell i (block occupies [i, i+len)).
      const e = i + len;
      if (e <= L) {
        let ok = true;
        for (let c = i; c < e; c++) { if (line[c] === E) { ok = false; break; } }
        if (ok) {
          if (e === L) v += bwd[j + 1][L];
          else if (line[e] !== F) v += bwd[j + 1][e + 1];
        }
      }
      bwd[j][i] = v;
    }
  }
  // Placement weights per (block j, start s); accumulate cover per cell.
  const cover = new Array<number>(L).fill(0);
  const diff = new Array<number>(L + 1).fill(0);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      let ok = true;
      for (let c = s; c < s + len; c++) { if (line[c] === E) { ok = false; break; } }
      if (!ok) continue;
      let before: number;
      if (s === 0) before = fwd[j][0];
      else if (line[s - 1] !== F) before = fwd[j][s - 1];
      else continue;
      const e = s + len;
      let after: number;
      if (e === L) after = bwd[j + 1][L];
      else if (line[e] !== F) after = bwd[j + 1][e + 1];
      else continue;
      const w = before * after;
      if (w === 0) continue;
      diff[s] += w;
      diff[s + len] -= w;
    }
  }
  let run = 0;
  const deduced: number[] = new Array<number>(L);
  for (let c = 0; c < L; c++) {
    run += diff[c];
    cover[c] = run;
    if (cover[c] >= total * (1 - 1e-9)) deduced[c] = F;
    else if (cover[c] <= total * 1e-9) deduced[c] = E;
    else deduced[c] = U;
  }
  // A known cell that the DP says is impossible means contradiction.
  for (let c = 0; c < L; c++) {
    if (line[c] === F && deduced[c] === E) return null;
    if (line[c] === E && deduced[c] === F) return null;
  }
  return { deduced, count: total };
}

// ---------------------------------------------------------------------------
// Component 2 — weighted line solver (beliefs / marginals)
// Same DP, but each unknown cell carries a belief weight w (P(filled)).
// An empty cell contributes (1-w), a filled cell w; known cells contribute
// 1 for their fixed value and 0 for the other. Returns marginals.
// Weights are clipped to [0.001, 0.999]; 0/0 falls back to 0.5.
// ---------------------------------------------------------------------------
export interface WeightedLineResult {
  deduced: number[];
  count: number; // total weighted count
  marginals: number[]; // per-cell P(filled) for unknown cells (0/1 for known)
}

export function weightedLine(line: number[], clue: number[], weights: number[]): WeightedLineResult | null {
  work.used += 1;
  const L = line.length;
  const k = clue.length;
  const w: number[] = new Array<number>(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === U) {
      const v = weights[c];
      w[c] = v < 0.001 ? 0.001 : v > 0.999 ? 0.999 : v;
    } else w[c] = 0.5; // unused for known cells
  }
  // fillW[c]: weight contributed if cell c is filled in a placement.
  // emptyW[c]: weight contributed if cell c is empty in a placement.
  const fillW: number[] = new Array<number>(L);
  const emptyW: number[] = new Array<number>(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === F) { fillW[c] = 1; emptyW[c] = 0; }
    else if (line[c] === E) { fillW[c] = 0; emptyW[c] = 1; }
    else { fillW[c] = w[c]; emptyW[c] = 1 - w[c]; }
  }
  // Prefix products of fillW, resetting to 1 after a zero (so a block
  // containing a zero-weight cell contributes 0, and the product never
  // underflows across a zero).
  const pref: number[] = new Array<number>(L + 1).fill(1);
  for (let c = 0; c < L; c++) {
    pref[c + 1] = fillW[c] === 0 ? 0 : pref[c] * fillW[c];
    if (fillW[c] === 0) pref[c + 1] = 0;
  }
  // Block fill product for [s, e): product of fillW, 0 if any cell is 0.
  // Recompute via pref with a zero-count prefix to stay exact.
  const zeroPref: number[] = new Array<number>(L + 1).fill(0);
  for (let c = 0; c < L; c++) zeroPref[c + 1] = zeroPref[c] + (fillW[c] === 0 ? 1 : 0);
  function blockProd(s: number, e: number): number {
    if (zeroPref[e] - zeroPref[s] > 0) return 0;
    let p = 1;
    for (let c = s; c < e; c++) p *= fillW[c];
    return p;
  }
  const fwd: number[][] = [];
  for (let j = 0; j <= k; j++) fwd.push(new Array<number>(L + 1).fill(0));
  fwd[0][0] = 1;
  for (let i = 1; i <= L; i++) fwd[0][i] = fwd[0][i - 1] * emptyW[i - 1];
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let v = fwd[j][i - 1] * emptyW[i - 1];
      const s = i - len;
      if (s >= 0) {
        const bp = blockProd(s, i);
        if (bp > 0) {
          if (s === 0) v += fwd[j - 1][0] * bp;
          else v += fwd[j - 1][s - 1] * emptyW[s - 1] * bp;
        }
      }
      fwd[j][i] = v;
    }
  }
  const total = fwd[k][L];
  if (total === 0) return null;
  const bwd: number[][] = [];
  for (let j = 0; j <= k; j++) bwd.push(new Array<number>(L + 1).fill(0));
  bwd[k][L] = 1;
  for (let i = L - 1; i >= 0; i--) bwd[k][i] = bwd[k][i + 1] * emptyW[i];
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let v = bwd[j][i + 1] * emptyW[i];
      const e = i + len;
      if (e <= L) {
        const bp = blockProd(i, e);
        if (bp > 0) {
          if (e === L) v += bwd[j + 1][L] * bp;
          else v += bwd[j + 1][e + 1] * emptyW[e] * bp;
        }
      }
      bwd[j][i] = v;
    }
  }
  // Marginals by direct positive-only summation over covered cells
  // (a difference array leaves ~1e-19 residue that hides forced-empty cells).
  const num: number[] = new Array<number>(L).fill(0);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      const bp = blockProd(s, s + len);
      if (bp === 0) continue;
      let before: number;
      if (s === 0) before = fwd[j][0];
      else before = fwd[j][s - 1] * emptyW[s - 1];
      const e = s + len;
      let after: number;
      if (e === L) after = bwd[j + 1][L];
      else after = bwd[j + 1][e + 1] * emptyW[e];
      const wt = before * bp * after;
      if (wt === 0) continue;
      for (let c = s; c < s + len; c++) num[c] += wt;
    }
  }
  const marginals: number[] = new Array<number>(L);
  const deduced: number[] = new Array<number>(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === F) { marginals[c] = 1; deduced[c] = F; }
    else if (line[c] === E) { marginals[c] = 0; deduced[c] = E; }
    else {
      const m = num[c] / total;
      marginals[c] = m;
      if (m >= 1 - 1e-9) deduced[c] = F;
      else if (m <= 1e-9) deduced[c] = E;
      else deduced[c] = U;
    }
  }
  return { deduced, count: total, marginals };
}

// ---------------------------------------------------------------------------
// Component 3 — incremental propagation
// Grid + per-line placement counts; dirty-line queue; only re-solve lines
// dirtied by a changed cell.
// ---------------------------------------------------------------------------
export interface SolverState {
  puzzle: Puzzle;
  grid: number[][]; // H rows x W cols, U/F/E
  rowCounts: number[]; // placement count from last deduce per row (0 = unsolved yet)
  colCounts: number[]; // placement count from last deduce per column
}

export function newState(puzzle: Puzzle): SolverState {
  const grid: number[][] = [];
  for (let r = 0; r < puzzle.H; r++) grid.push(new Array<number>(puzzle.W).fill(U));
  return { puzzle, grid, rowCounts: new Array<number>(puzzle.H).fill(0), colCounts: new Array<number>(puzzle.W).fill(0) };
}

export function cloneState(s: SolverState): SolverState {
  return {
    puzzle: s.puzzle,
    grid: s.grid.map(row => row.slice()),
    rowCounts: s.rowCounts.slice(),
    colCounts: s.colCounts.slice(),
  };
}

export function countUnknown(s: SolverState): number {
  let n = 0;
  for (let r = 0; r < s.puzzle.H; r++)
    for (let c = 0; c < s.puzzle.W; c++)
      if (s.grid[r][c] === U) n++;
  return n;
}

export type PropStatus = 'contradiction' | 'stuck' | 'solved';
export interface PropResult { status: PropStatus; failedLine?: string; }

export function propagate(s: SolverState, seeds?: Array<[number, number]>): PropResult {
  const { puzzle } = s;
  const H = puzzle.H, W = puzzle.W;
  const dirtyR = new Array<boolean>(H).fill(false);
  const dirtyC = new Array<boolean>(W).fill(false);
  const queue: Array<[number, number]> = []; // [0=row, 1=col, index]
  function markRow(r: number): void { if (!dirtyR[r]) { dirtyR[r] = true; queue.push([0, r]); } }
  function markCol(c: number): void { if (!dirtyC[c]) { dirtyC[c] = true; queue.push([1, c]); } }
  if (seeds && seeds.length > 0) {
    for (const [r, c] of seeds) { markRow(r); markCol(c); }
  } else {
    for (let r = 0; r < H; r++) markRow(r);
    for (let c = 0; c < W; c++) markCol(c);
  }
  let head = 0;
  while (head < queue.length) {
    const [kind, idx] = queue[head++];
    if (kind === 0) {
      dirtyR[idx] = false;
      const line = s.grid[idx].slice();
      const res = deduceLine(line, puzzle.rows[idx]);
      if (res === null) return { status: 'contradiction', failedLine: `row ${idx}` };
      s.rowCounts[idx] = res.count;
      for (let c = 0; c < W; c++) {
        const d = res.deduced[c];
        if (d !== U && s.grid[idx][c] === U) {
          s.grid[idx][c] = d;
          markCol(c);
        }
      }
    } else {
      dirtyC[idx] = false;
      const line: number[] = new Array<number>(H);
      for (let r = 0; r < H; r++) line[r] = s.grid[r][idx];
      const res = deduceLine(line, puzzle.cols[idx]);
      if (res === null) return { status: 'contradiction', failedLine: `col ${idx}` };
      s.colCounts[idx] = res.count;
      for (let r = 0; r < H; r++) {
        const d = res.deduced[r];
        if (d !== U && s.grid[r][idx] === U) {
          s.grid[r][idx] = d;
          markRow(r);
        }
      }
    }
  }
  return { status: countUnknown(s) === 0 ? 'solved' : 'stuck' };
}

// ---------------------------------------------------------------------------
// Component 4 — belief propagation (BP)
// Cavity-corrected, damped, warm-started message passing.
// Message store persists across BP calls within a puzzle (warm start).
// ---------------------------------------------------------------------------
export interface MsgStore {
  rowMsg: number[][]; // H x W
  colMsg: number[][]; // H x W
}

export function newMsgStore(puzzle: Puzzle): MsgStore {
  const rowMsg: number[][] = [];
  const colMsg: number[][] = [];
  for (let r = 0; r < puzzle.H; r++) {
    rowMsg.push(new Array<number>(puzzle.W).fill(0.5));
    colMsg.push(new Array<number>(puzzle.W).fill(0.5));
  }
  return { rowMsg, colMsg };
}

function cavity(m: number, w: number): number {
  const num = m * (1 - w);
  const den = num + (1 - m) * w;
  if (den === 0) return 0.5;
  return num / den;
}

function clipW(v: number): number {
  return v < 0.001 ? 0.001 : v > 0.999 ? 0.999 : v;
}

// Run `rounds` of BP on state s (grid as-is). Returns per-cell beliefs
// (H x W) or null if any line solve contradicts. Updates msgs in place.
export function beliefPropagation(s: SolverState, msgs: MsgStore, rounds: number): number[][] | null {
  const { puzzle } = s;
  const H = puzzle.H, W = puzzle.W;
  for (let round = 0; round < rounds; round++) {
    // Row pass: weights = column messages; update row messages.
    for (let r = 0; r < H; r++) {
      const line = s.grid[r].slice();
      const weights: number[] = new Array<number>(W);
      for (let c = 0; c < W; c++) weights[c] = clipW(msgs.colMsg[r][c]);
      const res = weightedLine(line, puzzle.rows[r], weights);
      if (res === null) return null;
      for (let c = 0; c < W; c++) {
        if (line[c] !== U) continue;
        const corrected = cavity(res.marginals[c], weights[c]);
        msgs.rowMsg[r][c] = 0.5 * msgs.rowMsg[r][c] + 0.5 * corrected;
      }
    }
    // Column pass: weights = fresh row messages; update column messages.
    for (let c = 0; c < W; c++) {
      const line: number[] = new Array<number>(H);
      for (let r = 0; r < H; r++) line[r] = s.grid[r][c];
      const weights: number[] = new Array<number>(H);
      for (let r = 0; r < H; r++) weights[r] = clipW(msgs.rowMsg[r][c]);
      const res = weightedLine(line, puzzle.cols[c], weights);
      if (res === null) return null;
      for (let r = 0; r < H; r++) {
        if (line[r] !== U) continue;
        const corrected = cavity(res.marginals[r], weights[r]);
        msgs.colMsg[r][c] = 0.5 * msgs.colMsg[r][c] + 0.5 * corrected;
      }
    }
  }
  const beliefs: number[][] = [];
  for (let r = 0; r < H; r++) {
    const brow: number[] = new Array<number>(W);
    for (let c = 0; c < W; c++) {
      const cell = s.grid[r][c];
      if (cell === F) brow[c] = 1;
      else if (cell === E) brow[c] = 0;
      else {
        const rm = msgs.rowMsg[r][c];
        const cm = msgs.colMsg[r][c];
        const num = rm * cm;
        const den = num + (1 - rm) * (1 - cm);
        brow[c] = den === 0 ? 0.5 : num / den;
      }
    }
    beliefs.push(brow);
  }
  return beliefs;
}

// ---------------------------------------------------------------------------
// Component 5 — trial, probe, branch, search
// ---------------------------------------------------------------------------
// trial: copy the state, set one cell, propagate seeded at that cell.
export function trial(s: SolverState, r: number, c: number, value: number): { state: SolverState; status: PropStatus } {
  const ns = cloneState(s);
  ns.grid[r][c] = value;
  const res = propagate(ns, [[r, c]]);
  return { state: ns, status: res.status };
}

function rowUnknown(s: SolverState, r: number): number {
  let n = 0;
  for (let c = 0; c < s.puzzle.W; c++) if (s.grid[r][c] === U) n++;
  return n;
}
function colUnknown(s: SolverState, c: number): number {
  let n = 0;
  for (let r = 0; r < s.puzzle.H; r++) if (s.grid[r][c] === U) n++;
  return n;
}

// probe: propagate, then tiered trial passes until a full pass fixes nothing.
// Modifies s in place. Returns the outcome status.
export function probe(s: SolverState, workAllowance: number, beliefs: number[][] | null): PropStatus {
  const startWork = work.used;
  const first = propagate(s);
  if (first.status !== 'stuck') return first.status;
  const { puzzle } = s;
  const H = puzzle.H, W = puzzle.W;
  // Repeat passes until a full pass fixes nothing.
  for (;;) {
    let fixedAny = false;
    // Tiered order: sort unknown cells by min(row/col unknown count),
    // ties by cell index.
    const rowU: number[] = new Array<number>(H);
    const colU: number[] = new Array<number>(W);
    for (let r = 0; r < H; r++) rowU[r] = rowUnknown(s, r);
    for (let c = 0; c < W; c++) colU[c] = colUnknown(s, c);
    const cells: Array<[number, number, number]> = []; // [key, r, c]
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (s.grid[r][c] === U) cells.push([Math.min(rowU[r], colU[c]), r, c]);
      }
    }
    cells.sort((a, b) => a[0] - b[0] || (a[1] * W + a[2]) - (b[1] * W + b[2]));
    for (const [, r, c] of cells) {
      if (work.used - startWork > workAllowance) return 'stuck';
      if (s.grid[r][c] !== U) continue; // fixed by an earlier cell in this pass
      const bel = beliefs ? beliefs[r][c] : 0.5;
      const v1 = bel >= 0.5 ? F : E;
      const v2 = v1 === F ? E : F;
      const t1 = trial(s, r, c, v1);
      if (t1.status === 'solved') {
        s.grid = t1.state.grid; s.rowCounts = t1.state.rowCounts; s.colCounts = t1.state.colCounts;
        return 'solved';
      }
      if (t1.status === 'contradiction') {
        // v1 impossible: fix v2.
        s.grid[r][c] = v2;
        const pr = propagate(s, [[r, c]]);
        if (pr.status === 'contradiction') return 'contradiction';
        if (pr.status === 'solved') return 'solved';
        fixedAny = true;
        continue;
      }
      const t2 = trial(s, r, c, v2);
      if (t2.status === 'solved') {
        s.grid = t2.state.grid; s.rowCounts = t2.state.rowCounts; s.colCounts = t2.state.colCounts;
        return 'solved';
      }
      if (t2.status === 'contradiction') {
        // v2 impossible: fix v1.
        s.grid[r][c] = v1;
        const pr = propagate(s, [[r, c]]);
        if (pr.status === 'contradiction') return 'contradiction';
        if (pr.status === 'solved') return 'solved';
        fixedAny = true;
        continue;
      }
      // Both stuck: fix cells the two trials agree on, then re-propagate.
      const agreed: Array<[number, number]> = [];
      for (let rr = 0; rr < H; rr++) {
        for (let cc = 0; cc < W; cc++) {
          if (s.grid[rr][cc] === U && t1.state.grid[rr][cc] !== U && t1.state.grid[rr][cc] === t2.state.grid[rr][cc]) {
            agreed.push([rr, cc]);
          }
        }
      }
      if (agreed.length > 0) {
        for (const [rr, cc] of agreed) s.grid[rr][cc] = t1.state.grid[rr][cc];
        const pr = propagate(s, agreed);
        if (pr.status === 'contradiction') return 'contradiction';
        if (pr.status === 'solved') return 'solved';
        fixedAny = true;
      }
    }
    if (!fixedAny) return 'stuck';
  }
}

// branchCell: first unknown cell of the line (rows scanned first, then
// columns) with the fewest unknown cells; ties keep the earliest line.
export function branchCell(s: SolverState): [number, number] | null {
  const { puzzle } = s;
  const H = puzzle.H, W = puzzle.W;
  let bestCount = Infinity;
  let best: [number, number] | null = null;
  for (let r = 0; r < H; r++) {
    const n = rowUnknown(s, r);
    if (n > 0 && n < bestCount) {
      bestCount = n;
      for (let c = 0; c < W; c++) { if (s.grid[r][c] === U) { best = [r, c]; break; } }
    }
  }
  for (let c = 0; c < W; c++) {
    const n = colUnknown(s, c);
    if (n > 0 && n < bestCount) {
      bestCount = n;
      for (let r = 0; r < H; r++) { if (s.grid[r][c] === U) { best = [r, c]; break; } }
    }
  }
  return best;
}

// dfsSearch: recursive DFS with probing as the settle step.
// Returns the solved grid or null. Works on a clone; the caller's state is untouched.
export function dfsSearch(start: SolverState, workBudget: number, beliefs: number[][] | null): number[][] | null {
  const budgetEnd = work.used + workBudget;
  const root = cloneState(start);
  function dfs(s: SolverState, depth: number): number[][] | null {
    if (work.used >= budgetEnd) return null;
    if (depth > 1500) return null;
    const allow = Math.min(30000, budgetEnd - work.used);
    const st = probe(s, allow, beliefs);
    if (st === 'contradiction') return null;
    if (st === 'solved') return s.grid;
    if (work.used >= budgetEnd) return null;
    const bc = branchCell(s);
    if (bc === null) return null;
    const [r, c] = bc;
    const bel = beliefs ? beliefs[r][c] : 0.5;
    const v1 = bel >= 0.5 ? F : E;
    const v2 = v1 === F ? E : F;
    for (const v of [v1, v2]) {
      if (work.used >= budgetEnd) return null;
      const t = trial(s, r, c, v);
      if (t.status === 'contradiction') continue;
      if (t.status === 'solved') return t.state.grid;
      const got = dfs(t.state, depth + 1);
      if (got !== null) return got;
    }
    return null;
  }
  return dfs(root, 0);
}

// ---------------------------------------------------------------------------
// Component 6 — verify + output
// ---------------------------------------------------------------------------
export function verifyGrid(puzzle: Puzzle, grid: number[][]): boolean {
  // Recompute each row/column clue from the grid and compare.
  for (let r = 0; r < puzzle.H; r++) {
    const runs: number[] = [];
    let n = 0;
    for (let c = 0; c < puzzle.W; c++) {
      if (grid[r][c] === F) n++;
      else if (n > 0) { runs.push(n); n = 0; }
    }
    if (n > 0) runs.push(n);
    const want = puzzle.rows[r];
    if (runs.length !== want.length || !runs.every((v, i) => v === want[i])) return false;
  }
  for (let c = 0; c < puzzle.W; c++) {
    const runs: number[] = [];
    let n = 0;
    for (let r = 0; r < puzzle.H; r++) {
      if (grid[r][c] === F) n++;
      else if (n > 0) { runs.push(n); n = 0; }
    }
    if (n > 0) runs.push(n);
    const want = puzzle.cols[c];
    if (runs.length !== want.length || !runs.every((v, i) => v === want[i])) return false;
  }
  return true;
}

export function gridToText(grid: number[][]): string {
  return grid.map(row => row.map(v => (v === F ? '#' : '.')).join('')).join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Solver driver (one puzzle) — Phase A (BP decimation), Phase B (snapshot
// search), Phase C (fallback). Spec-faithful: NO per-puzzle cap, NO trial cap.
// ---------------------------------------------------------------------------
export const GLOBAL_WORK_CAP = 700000;
export const PHASE_B_TOTAL_CAP = 300000;
export const PHASE_B_PER_K = 100000;
export const LADDER = [10, 20, 30, 15, 5];

export function solvePuzzle(puzzle: Puzzle, reserve: number): number[][] {
  const state = newState(puzzle);
  const msgs = newMsgStore(puzzle);
  const snapshots = new Map<number, SolverState>();
  let batches = 0;
  let bpCalls = 0;
  let seeds: Array<[number, number]> | undefined = undefined;
  let phaseAContradiction = false;
  // Phase A — BP decimation.
  while (batches < 300 && bpCalls < 150 && work.used < GLOBAL_WORK_CAP) {
    const pr = propagate(state, seeds);
    if (pr.status === 'contradiction') { phaseAContradiction = true; break; }
    if (pr.status === 'solved') {
      if (verifyGrid(puzzle, state.grid)) return state.grid;
      break;
    }
    // Stuck: run BP.
    bpCalls++;
    const rounds = bpCalls === 1 ? 25 : 5;
    const beliefs = beliefPropagation(state, msgs, rounds);
    if (beliefs === null) { phaseAContradiction = true; break; }
    // Collect unknown cells with certainty = |belief - 0.5| + 0.5.
    const { puzzle: pz } = state;
    const cands: Array<{ r: number; c: number; cert: number; bel: number }> = [];
    for (let r = 0; r < pz.H; r++) {
      for (let c = 0; c < pz.W; c++) {
        if (state.grid[r][c] === U) {
          const bel = beliefs[r][c];
          cands.push({ r, c, cert: Math.abs(bel - 0.5) + 0.5, bel });
        }
      }
    }
    if (cands.length === 0) break;
    cands.sort((a, b) => b.cert - a.cert || (a.r * pz.W + a.c) - (b.r * pz.W + b.c));
    const batch: Array<[number, number]> = [];
    for (const cand of cands) {
      if (batch.length >= 40) break;
      if (cand.cert >= 0.99) batch.push([cand.r, cand.c]);
    }
    if (batch.length === 0) batch.push([cands[0].r, cands[0].c]);
    for (const [r, c] of batch) {
      state.grid[r][c] = beliefs[r][c] >= 0.5 ? F : E;
    }
    seeds = batch;
    batches++;
    if (batches === 5 || batches === 10 || batches === 15 || batches === 20 || batches === 30) {
      snapshots.set(batches, cloneState(state));
    }
  }
  void phaseAContradiction;
  // Phase A may have solved (and verified) above; if the state is solved now, return it.
  if (countUnknown(state) === 0 && verifyGrid(puzzle, state.grid)) return state.grid;
  // Phase B — search from snapshots, ladder order.
  let phaseBWork = 0;
  for (const K of LADDER) {
    const snap = snapshots.get(K);
    if (!snap) continue;
    const remaining = GLOBAL_WORK_CAP - work.used;
    const budget = Math.min(PHASE_B_PER_K, PHASE_B_TOTAL_CAP - phaseBWork, remaining - reserve);
    if (budget < 20000) break;
    const freshMsgs = newMsgStore(puzzle);
    const beliefs = beliefPropagation(snap, freshMsgs, 5);
    if (beliefs === null) continue;
    const before = work.used;
    const got = dfsSearch(snap, budget, beliefs);
    phaseBWork += work.used - before;
    if (got !== null && verifyGrid(puzzle, got)) return got;
  }
  // Phase C — fallback: current grid with unknowns emptied.
  const out: number[][] = state.grid.map(row => row.map(v => (v === F ? F : E)));
  return out;
}

// ---------------------------------------------------------------------------
// Entrypoint
// ---------------------------------------------------------------------------
export function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  resetWork();
  const ids = fs.readdirSync(inputDir).filter(d => {
    try { return fs.statSync(path.join(inputDir, d)).isDirectory(); } catch { return false; }
  });
  const puzzles: Puzzle[] = [];
  for (const id of ids) {
    try { puzzles.push(parsePuzzleFile(id, path.join(inputDir, id, 'puzzle.txt'))); } catch { /* skip unreadable */ }
  }
  puzzles.sort((a, b) => (a.W * a.H - b.W * b.H) || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0));
  const n = puzzles.length;
  for (let pi = 0; pi < n; pi++) {
    const puzzle = puzzles[pi];
    const reserve = 30000 * (n - 1 - pi);
    const grid = solvePuzzle(puzzle, reserve);
    const outDir = path.join(outputDir, puzzle.id);
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, 'solution.txt'), gridToText(grid), 'utf8');
  }
}

// Run the entrypoint only when executed directly (node main.ts), not when
// imported by a test harness.
import { fileURLToPath } from 'node:url';
const __isMain = (() => {
  try {
    return !!process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
  } catch { return false; }
})();
if (__isMain) main();
