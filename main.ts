// Nonogram solver — written from scratch for make.fun nonogram-solver-01-run-20261202.
// Reads /input/i001..i010/puzzle.txt, writes /output/<id>/solution.txt.
// Strategy: exact line solving by forward/backward DP over block placements,
// constraint propagation to a fixpoint, then depth-first search branching on the
// most constrained line's placements (single-cell branch as fallback).
// Fully deterministic: budgets are counted in search nodes, never wall-clock time.
// No randomness, no clock reads, no environment reads, no network.
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = '/input';
const OUTPUT_DIR = '/output';

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

type Clue = number[];

interface Puzzle {
  w: number;
  h: number;
  rows: Clue[];
  cols: Clue[];
}

// ---- scratch buffers for the line DP (reused; solveLine is never re-entered) ----
const MAXN = 80;
const MAXK = 80;
const F = new Uint8Array((MAXN + 1) * (MAXK + 1));
const B = new Uint8Array((MAXN + 1) * (MAXK + 1));
const EMPTY_PREF = new Int32Array(MAXN + 1);
const FILL_PREF = new Int32Array(MAXN + 1);

function fAt(i: number, j: number, k: number): number { return F[i * (k + 1) + j]; }
function fSet(i: number, j: number, k: number, v: number): void { F[i * (k + 1) + j] = v; }
function bAt(i: number, j: number, k: number): number { return B[i * (k + 1) + j]; }
function bSet(i: number, j: number, k: number, v: number): void { B[i * (k + 1) + j] = v; }

interface LineSolve {
  feasible: boolean;
  canFill: Uint8Array; // 1 = cell may be filled in some completion
  canEmpty: Uint8Array; // 1 = cell may be empty in some completion
}

const LS_CAN_FILL = new Uint8Array(MAXN);
const LS_CAN_EMPTY = new Uint8Array(MAXN);

// Solve one line: clue blocks, current values v (length n, UNKNOWN/EMPTY/FILLED).
// Returns per-cell possibility flags; feasible=false when no completion exists.
function solveLine(clue: Clue, v: Uint8Array, n: number): LineSolve {
  const k = clue.length;
  for (let i = 0; i < n; i++) { LS_CAN_FILL[i] = 0; LS_CAN_EMPTY[i] = 0; }
  if (k === 0) {
    let feasible = true;
    for (let i = 0; i < n; i++) {
      if (v[i] === FILLED) { feasible = false; break; }
      LS_CAN_EMPTY[i] = 1;
    }
    return { feasible, canFill: LS_CAN_FILL, canEmpty: LS_CAN_EMPTY };
  }
  EMPTY_PREF[0] = 0;
  FILL_PREF[0] = 0;
  for (let i = 0; i < n; i++) {
    EMPTY_PREF[i + 1] = EMPTY_PREF[i] + (v[i] === EMPTY ? 1 : 0);
    FILL_PREF[i + 1] = FILL_PREF[i] + (v[i] === FILLED ? 1 : 0);
  }
  const blockOk = (s: number, len: number): boolean =>
    EMPTY_PREF[s + len] - EMPTY_PREF[s] === 0;
  // F[i][j]: first j blocks fit in cells [0..i).
  for (let i = 0; i <= n; i++) fSet(i, 0, k, FILL_PREF[i] === 0 ? 1 : 0);
  for (let j = 1; j <= k; j++) fSet(0, j, k, 0);
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= k; j++) {
      let ok = 0;
      if (v[i - 1] !== FILLED && fAt(i - 1, j, k)) ok = 1;
      else {
        const b = clue[j - 1];
        if (i >= b) {
          const s = i - b;
          if (blockOk(s, b) && (s === 0 || v[s - 1] !== FILLED)) {
            const prev = s === 0 ? (j - 1 === 0 ? 1 : 0) : fAt(s - 1, j - 1, k);
            if (prev) ok = 1;
          }
        }
      }
      fSet(i, j, k, ok);
    }
  }
  // B[i][j]: blocks [j..k) fit in cells [i..n).
  for (let i = 0; i <= n; i++) bSet(i, k, k, FILL_PREF[n] - FILL_PREF[i] === 0 ? 1 : 0);
  for (let j = 0; j < k; j++) bSet(n, j, k, 0);
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let ok = 0;
      if (v[i] !== FILLED && bAt(i + 1, j, k)) ok = 1;
      else {
        const b = clue[j];
        if (i + b <= n && blockOk(i, b)) {
          const after = i + b;
          let rest = 0;
          if (after === n) rest = j + 1 === k ? 1 : 0;
          else if (v[after] !== FILLED) rest = bAt(after + 1, j + 1, k);
          if (rest) ok = 1;
        }
      }
      bSet(i, j, k, ok);
    }
  }
  const feasible = fAt(n, k, k) === 1;
  if (!feasible) return { feasible: false, canFill: LS_CAN_FILL, canEmpty: LS_CAN_EMPTY };
  // Cell i may be empty iff some split (first j blocks before i, rest after i).
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= k; j++) {
      if (fAt(i, j, k) && bAt(i + 1, j, k)) { LS_CAN_EMPTY[i] = 1; break; }
    }
  }
  // Cell i may be filled iff some block j placed at [s..e] covers i.
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (!blockOk(s, b)) continue;
      if (s > 0 && v[s - 1] === FILLED) continue;
      const e = s + b - 1;
      if (e + 1 < n && v[e + 1] === FILLED) continue;
      const pre = s === 0 ? (j === 0 ? 1 : 0) : fAt(s - 1, j, k);
      if (!pre) continue;
      const post = e === n - 1 ? (j + 1 === k ? 1 : 0) : bAt(e + 2, j + 1, k);
      if (!post) continue;
      for (let i = s; i <= e; i++) LS_CAN_FILL[i] = 1;
    }
  }
  return { feasible: true, canFill: LS_CAN_FILL, canEmpty: LS_CAN_EMPTY };
}

// ---- counting DP: per-cell fill marginals of one line ----
// Same recurrences as solveLine, but counting completions (floats; counts here
// stay far below 2^53 for a single line). fillCount[i] = # completions with
// cell i filled; total = # completions. Returns null when infeasible.
const FC = new Float64Array((MAXN + 1) * (MAXK + 1));
const BC = new Float64Array((MAXN + 1) * (MAXK + 1));
const MARG_FILL = new Float64Array(MAXN);

function countLine(clue: Clue, v: Uint8Array, n: number): { total: number; fill: Float64Array } | null {
  const k = clue.length;
  if (k === 0) {
    for (let i = 0; i < n; i++) if (v[i] === FILLED) return null;
    for (let i = 0; i < n; i++) MARG_FILL[i] = 0;
    return { total: 1, fill: MARG_FILL };
  }
  EMPTY_PREF[0] = 0;
  FILL_PREF[0] = 0;
  for (let i = 0; i < n; i++) {
    EMPTY_PREF[i + 1] = EMPTY_PREF[i] + (v[i] === EMPTY ? 1 : 0);
    FILL_PREF[i + 1] = FILL_PREF[i] + (v[i] === FILLED ? 1 : 0);
  }
  const blockOk = (s: number, len: number): boolean => EMPTY_PREF[s + len] - EMPTY_PREF[s] === 0;
  const fcAt = (i: number, j: number): number => FC[i * (k + 1) + j];
  const fcSet = (i: number, j: number, val: number): void => { FC[i * (k + 1) + j] = val; };
  const bcAt = (i: number, j: number): number => BC[i * (k + 1) + j];
  const bcSet = (i: number, j: number, val: number): void => { BC[i * (k + 1) + j] = val; };
  for (let i = 0; i <= n; i++) fcSet(i, 0, FILL_PREF[i] === 0 ? 1 : 0);
  for (let j = 1; j <= k; j++) fcSet(0, j, 0);
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= k; j++) {
      let ways = 0;
      if (v[i - 1] !== FILLED) ways += fcAt(i - 1, j);
      const b = clue[j - 1];
      if (i >= b) {
        const s = i - b;
        if (blockOk(s, b) && (s === 0 || v[s - 1] !== FILLED)) {
          const prev = s === 0 ? (j - 1 === 0 ? 1 : 0) : fcAt(s - 1, j - 1);
          ways += prev;
        }
      }
      fcSet(i, j, ways);
    }
  }
  for (let i = 0; i <= n; i++) bcSet(i, k, FILL_PREF[n] - FILL_PREF[i] === 0 ? 1 : 0);
  for (let j = 0; j < k; j++) bcSet(n, j, 0);
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let ways = 0;
      if (v[i] !== FILLED) ways += bcAt(i + 1, j);
      const b = clue[j];
      if (i + b <= n && blockOk(i, b)) {
        const after = i + b;
        let rest = 0;
        if (after === n) rest = j + 1 === k ? 1 : 0;
        else if (v[after] !== FILLED) rest = bcAt(after + 1, j + 1);
        ways += rest;
      }
      bcSet(i, j, ways);
    }
  }
  const total = fcAt(n, k);
  if (total === 0) return null;
  for (let i = 0; i < n; i++) MARG_FILL[i] = 0;
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (!blockOk(s, b)) continue;
      if (s > 0 && v[s - 1] === FILLED) continue;
      const e = s + b - 1;
      if (e + 1 < n && v[e + 1] === FILLED) continue;
      const pre = s === 0 ? (j === 0 ? 1 : 0) : fcAt(s - 1, j);
      if (pre === 0) continue;
      const post = e === n - 1 ? (j + 1 === k ? 1 : 0) : bcAt(e + 2, j + 1);
      if (post === 0) continue;
      const ways = pre * post;
      for (let i = s; i <= e; i++) MARG_FILL[i] += ways;
    }
  }
  return { total, fill: MARG_FILL };
}

// ---- placement enumeration (capped), for branching ----
interface EnumResult {
  list: Uint8Array[]; // each a full line assignment (EMPTY/FILLED)
  count: number; // exact while <= cap, else cap+1
}

function enumeratePlacements(clue: Clue, v: Uint8Array, n: number, cap: number): EnumResult {
  const list: Uint8Array[] = [];
  let count = 0;
  const cur = new Uint8Array(n);
  // suffix minimum length needed for blocks j..k-1 (blocks + separators)
  const k = clue.length;
  const minLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) minLen[j] = minLen[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  function rec(pos: number, j: number): void {
    if (count > cap) return;
    if (j === k) {
      for (let i = pos; i < n; i++) {
        if (v[i] === FILLED) return;
        cur[i] = EMPTY;
      }
      count++;
      if (count <= cap) list.push(cur.slice());
      return;
    }
    const b = clue[j];
    const lastStart = n - minLen[j];
    for (let s = pos; s <= lastStart; s++) {
      // cells [pos..s) must be empty-compatible
      let ok = true;
      for (let i = pos; i < s; i++) if (v[i] === FILLED) { ok = false; break; }
      if (!ok) break; // further starts only extend the filled cell's range
      for (let i = s; i < s + b; i++) if (v[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (s + b < n && v[s + b] === FILLED) continue; // separator cell
      for (let i = pos; i < s; i++) cur[i] = EMPTY;
      for (let i = s; i < s + b; i++) cur[i] = FILLED;
      if (s + b < n) cur[s + b] = EMPTY; // the separator after this block
      rec(s + b + 1, j + 1);
      if (count > cap) return;
    }
  }
  rec(0, 0);
  return { list, count };
}

// ---- grid helpers ----
function getRow(grid: Uint8Array, w: number, r: number, out: Uint8Array): void {
  for (let c = 0; c < w; c++) out[c] = grid[r * w + c];
}
function setRow(grid: Uint8Array, w: number, r: number, line: Uint8Array): void {
  for (let c = 0; c < w; c++) grid[r * w + c] = line[c];
}
function getCol(grid: Uint8Array, w: number, h: number, c: number, out: Uint8Array): void {
  for (let r = 0; r < h; r++) out[r] = grid[r * w + c];
}
function setCol(grid: Uint8Array, w: number, h: number, c: number, line: Uint8Array): void {
  for (let r = 0; r < h; r++) grid[r * w + c] = line[r];
}

// Propagate line constraints to a fixpoint.
// seed: line codes to start from (code = r for rows, h+c for columns); null = all.
// A fully decided line is never reprocessed: its cells cannot change any more
// (propagation only ever fills UNKNOWN cells), and it was verified consistent
// when its last cell was decided. Mutates grid in place.
function propagate(grid: Uint8Array, p: Puzzle, seed: number[] | null): 'solved' | 'ok' | 'contradiction' {
  const { w, h } = p;
  const lineBuf = new Uint8Array(Math.max(w, h));
  const q: number[] = [];
  const inQ = new Uint8Array(h + w);
  const enqueue = (code: number): void => { if (!inQ[code]) { q.push(code); inQ[code] = 1; } };
  if (seed === null) {
    for (let r = 0; r < h; r++) enqueue(r);
    for (let c = 0; c < w; c++) enqueue(h + c);
  } else {
    for (const code of seed) enqueue(code);
  }
  let head = 0;
  while (head < q.length) {
    const code = q[head++];
    inQ[code] = 0;
    let isRow: boolean;
    let idx: number;
    let clue: Clue;
    let n: number;
    if (code < h) { isRow = true; idx = code; clue = p.rows[idx]; n = w; }
    else { isRow = false; idx = code - h; clue = p.cols[idx]; n = h; }
    if (isRow) getRow(grid, w, idx, lineBuf); else getCol(grid, w, h, idx, lineBuf);
    let hasUnknown = false;
    for (let i = 0; i < n; i++) if (lineBuf[i] === UNKNOWN) { hasUnknown = true; break; }
    if (!hasUnknown) continue; // decided line: already verified, cannot change
    const res = solveLine(clue, lineBuf, n);
    if (!res.feasible) return 'contradiction';
    let changed = false;
    const changedCells: number[] = [];
    for (let i = 0; i < n; i++) {
      if (lineBuf[i] !== UNKNOWN) continue;
      if (!res.canFill[i] && !res.canEmpty[i]) return 'contradiction';
      if (!res.canFill[i]) {
        if (isRow) grid[idx * w + i] = EMPTY; else grid[i * w + idx] = EMPTY;
        changed = true;
        changedCells.push(i);
      } else if (!res.canEmpty[i]) {
        if (isRow) grid[idx * w + i] = FILLED; else grid[i * w + idx] = FILLED;
        changed = true;
        changedCells.push(i);
      }
    }
    if (changed) {
      // only the perpendicular lines through cells that actually changed
      if (isRow) {
        for (const c of changedCells) enqueue(h + c);
      } else {
        for (const r of changedCells) enqueue(r);
      }
    }
  }
  for (let i = 0; i < w * h; i++) if (grid[i] === UNKNOWN) return 'ok';
  return 'solved';
}

// ---- search ----
let nodes = 0;
let trials = 0;

function countUnknown(grid: Uint8Array, w: number, h: number): number {
  let n = 0;
  for (let i = 0; i < w * h; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Trial: set one cell, propagate incrementally (only its row+column seeded).
// Returns the propagated copy, or null on contradiction. Counts as work.
function tryAssign(grid: Uint8Array, p: Puzzle, r: number, c: number, val: number): Uint8Array | null {
  trials++;
  const child = grid.slice();
  child[r * p.w + c] = val;
  const st = propagate(child, p, [r, p.h + c]);
  return st === 'contradiction' ? null : child;
}

// The unsolved line with the fewest completions: among the 6 lines with the
// fewest unknown cells, enumerate placements (capped) and take the minimum.
// Returns null when no unsolved line remains (or a line has no completion).
function mostConstrainedLine(grid: Uint8Array, p: Puzzle, cap: number): { isRow: boolean; idx: number; en: EnumResult } | null {
  const { w, h } = p;
  const lineBuf = new Uint8Array(Math.max(w, h));
  const cands: { isRow: boolean; idx: number; unk: number }[] = [];
  for (let r = 0; r < h; r++) {
    let unk = 0;
    for (let c = 0; c < w; c++) if (grid[r * w + c] === UNKNOWN) unk++;
    if (unk > 0) cands.push({ isRow: true, idx: r, unk });
  }
  for (let c = 0; c < w; c++) {
    let unk = 0;
    for (let r = 0; r < h; r++) if (grid[r * w + c] === UNKNOWN) unk++;
    if (unk > 0) cands.push({ isRow: false, idx: c, unk });
  }
  if (cands.length === 0) return null;
  cands.sort((a, b) => a.unk - b.unk || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
  let best: { isRow: boolean; idx: number; en: EnumResult } | null = null;
  const tried = Math.min(6, cands.length);
  for (let t = 0; t < tried; t++) {
    const cand = cands[t];
    const clue = cand.isRow ? p.rows[cand.idx] : p.cols[cand.idx];
    const n = cand.isRow ? w : h;
    if (cand.isRow) getRow(grid, w, cand.idx, lineBuf); else getCol(grid, w, h, cand.idx, lineBuf);
    const en = enumeratePlacements(clue, lineBuf, n, cap);
    if (en.count === 0) return null; // contradiction (should not happen after propagate)
    if (!best || en.count < best.en.count) {
      best = { isRow: cand.isRow, idx: cand.idx, en };
      if (en.count <= 2) break;
    }
  }
  return best;
}

// Probing: for undecided cells of the most constrained lines, test both values;
// when exactly one contradicts, force the other. Passes run over candidate
// lines in order of increasing placements until a pass forces nothing.
// Deterministic, bounded by maxTrials trial propagations. Mutates grid.
function probe(grid: Uint8Array, p: Puzzle, maxTrials: number): 'solved' | 'ok' | 'contradiction' {
  const { w, h } = p;
  const lineBuf = new Uint8Array(Math.max(w, h));
  let used = 0;
  for (;;) {
    // candidate lines: the 8 with fewest unknowns, ordered by placements
    const cands: { isRow: boolean; idx: number; unk: number }[] = [];
    for (let r = 0; r < h; r++) {
      let unk = 0;
      for (let c = 0; c < w; c++) if (grid[r * w + c] === UNKNOWN) unk++;
      if (unk > 0) cands.push({ isRow: true, idx: r, unk });
    }
    for (let c = 0; c < w; c++) {
      let unk = 0;
      for (let r = 0; r < h; r++) if (grid[r * w + c] === UNKNOWN) unk++;
      if (unk > 0) cands.push({ isRow: false, idx: c, unk });
    }
    if (cands.length === 0) return 'solved';
    cands.sort((a, b) => a.unk - b.unk || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
    const lines: { isRow: boolean; idx: number; en: EnumResult }[] = [];
    const tried = Math.min(8, cands.length);
    for (let t = 0; t < tried; t++) {
      const cand = cands[t];
      const clue = cand.isRow ? p.rows[cand.idx] : p.cols[cand.idx];
      const n = cand.isRow ? w : h;
      if (cand.isRow) getRow(grid, w, cand.idx, lineBuf); else getCol(grid, w, h, cand.idx, lineBuf);
      const en = enumeratePlacements(clue, lineBuf, n, 32);
      if (en.count === 0) return 'contradiction';
      lines.push({ isRow: cand.isRow, idx: cand.idx, en });
    }
    lines.sort((a, b) => a.en.count - b.en.count || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
    let forced = false;
    for (const line of lines) {
      if (forced || used >= maxTrials) break;
      const n = line.isRow ? w : h;
      if (line.isRow) getRow(grid, w, line.idx, lineBuf); else getCol(grid, w, h, line.idx, lineBuf);
      for (let i = 0; i < n; i++) {
        if (lineBuf[i] !== UNKNOWN) continue;
        if (used >= maxTrials) return countUnknown(grid, w, h) === 0 ? 'solved' : 'ok';
        const r = line.isRow ? line.idx : i;
        const c = line.isRow ? i : line.idx;
        used++;
        const asFilled = tryAssign(grid, p, r, c, FILLED);
        if (asFilled === null) {
          grid[r * w + c] = EMPTY;
          const st = propagate(grid, p, [r, h + c]);
          if (st !== 'ok') return st;
          forced = true;
          break;
        }
        if (countUnknown(asFilled, w, h) === 0) { grid.set(asFilled); return 'solved'; }
        if (used >= maxTrials) return countUnknown(grid, w, h) === 0 ? 'solved' : 'ok';
        used++;
        const asEmpty = tryAssign(grid, p, r, c, EMPTY);
        if (asEmpty === null) {
          grid[r * w + c] = FILLED;
          const st = propagate(grid, p, [r, h + c]);
          if (st !== 'ok') return st;
          forced = true;
          break;
        }
        if (countUnknown(asEmpty, w, h) === 0) { grid.set(asEmpty); return 'solved'; }
      }
    }
    if (!forced) return countUnknown(grid, w, h) === 0 ? 'solved' : 'ok';
  }
}

function dfs(grid: Uint8Array, p: Puzzle, budget: number, depth: number, seed: number[] | null): Uint8Array | null {
  nodes++;
  if (nodes > budget) return null;
  const st = propagate(grid, p, seed);
  if (st === 'contradiction') return null;
  if (st === 'solved') return grid;
  // shallow probing: a cheap force here can collapse the whole subtree.
  // At the root the budget is generous; deeper nodes get a small probe.
  {
    const pst = probe(grid, p, depth === 0 ? rootProbeTrials : 0);
    if (pst === 'contradiction') return null;
    if (pst === 'solved') return grid;
  }
  const { w, h } = p;
  const lineBuf = new Uint8Array(Math.max(w, h));
  const best = mostConstrainedLine(grid, p, 256);
  if (!best) return null;
  if (best.en.count <= 256 && best.en.count >= 2) {
    // Branch over the line's placements. When there are few of them, try the
    // best first by agreement with the perpendicular lines' fill marginals
    // (counting DP); when there are many, enumeration order (scoring them
    // all would cost more than it saves).
    const seed2: number[] = [];
    if (best.isRow) { for (let c = 0; c < w; c++) seed2.push(h + c); }
    else { for (let r = 0; r < h; r++) seed2.push(r); }
    let ordered: Uint8Array[] = best.en.list;
    if (best.en.count <= 256) {
      const perp = new Float64Array(w * h);
      const lb2 = new Uint8Array(Math.max(w, h));
      if (best.isRow) {
        for (let c = 0; c < w; c++) {
          getCol(grid, w, h, c, lb2);
          const m = countLine(p.cols[c], lb2, h);
          if (!m) return null;
          for (let r = 0; r < h; r++) perp[c * h + r] = m.fill[r] / m.total;
        }
      } else {
        for (let r = 0; r < h; r++) {
          getRow(grid, w, r, lb2);
          const m = countLine(p.rows[r], lb2, w);
          if (!m) return null;
          for (let c = 0; c < w; c++) perp[r * w + c] = m.fill[c] / m.total;
        }
      }
      const scored = best.en.list.map((pl) => {
        let score = 0;
        if (best.isRow) {
          for (let c = 0; c < w; c++) {
            const pr = Math.min(1 - 1e-9, Math.max(1e-9, perp[c * h + best.idx]));
            score += pl[c] === FILLED ? Math.log(pr) : Math.log(1 - pr);
          }
        } else {
          for (let r = 0; r < h; r++) {
            const pr = Math.min(1 - 1e-9, Math.max(1e-9, perp[r * w + best.idx]));
            score += pl[r] === FILLED ? Math.log(pr) : Math.log(1 - pr);
          }
        }
        return { pl, score };
      });
      scored.sort((a, b) => b.score - a.score);
      ordered = scored.map((x) => x.pl);
    }
    for (const placement of ordered) {
      const child = grid.slice();
      if (best.isRow) setRow(child, w, best.idx, placement);
      else setCol(child, w, h, best.idx, placement);
      const r = dfs(child, p, budget, depth + 1, seed2);
      if (r) return r;
      if (nodes > budget) return null;
    }
    return null;
  }
  // Fallback: branch on a single cell of the best line. When the line's
  // placements were fully enumerated (count <= 256), use their frequencies:
  // pick the most skewed undecided cell and try its majority value first.
  // Otherwise take the first undecided cell with a fill-ratio order.
  const n = best.isRow ? w : h;
  if (best.isRow) getRow(grid, w, best.idx, lineBuf); else getCol(grid, w, h, best.idx, lineBuf);
  const clue = best.isRow ? p.rows[best.idx] : p.cols[best.idx];
  let cell = -1;
  let cellVal = FILLED;
  if (best.en.count >= 2 && best.en.count <= 256) {
    const fillCount = new Int32Array(n);
    for (const pl of best.en.list) for (let i = 0; i < n; i++) if (pl[i] === FILLED) fillCount[i]++;
    let bestSkew = Infinity;
    for (let i = 0; i < n; i++) {
      if (lineBuf[i] !== UNKNOWN) continue;
      const minority = Math.min(fillCount[i], best.en.count - fillCount[i]);
      if (minority < bestSkew) { bestSkew = minority; cell = i; cellVal = fillCount[i] >= best.en.count - fillCount[i] ? FILLED : EMPTY; }
    }
  }
  if (cell < 0) {
    for (let i = 0; i < n; i++) if (lineBuf[i] === UNKNOWN) { cell = i; break; }
    if (cell < 0) return null;
    const fillRatio = clue.reduce((a, b) => a + b, 0) / n;
    cellVal = fillRatio >= 0.5 ? FILLED : EMPTY;
  }
  const br = best.isRow ? best.idx : cell;
  const bc = best.isRow ? cell : best.idx;
  const order = cellVal === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const val of order) {
    const child = grid.slice();
    child[br * w + bc] = val;
    const r = dfs(child, p, budget, depth + 1, [br, h + bc]);
    if (r) return r;
    if (nodes > budget) return null;
  }
  return null;
}

let rootProbeTrials = 400;

function solvePuzzle(p: Puzzle, budget: number): Uint8Array {
  nodes = 0;
  trials = 0;
  rootProbeTrials = p.w * p.h <= 900 ? 100 : p.w * p.h <= 2500 ? 400 : 200;
  const grid = new Uint8Array(p.w * p.h);
  const solved = dfs(grid, p, budget, 0, null);
  const out = solved ?? grid;
  // Fill any remaining unknowns with EMPTY ('.') so the output is well-formed.
  for (let i = 0; i < out.length; i++) if (out[i] === UNKNOWN) out[i] = EMPTY;
  return out;
}

// ---- io ----
function parsePuzzle(text: string): Puzzle {
  const lines = text.split(/\r?\n/);
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const parseClue = (s: string): Clue => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: Clue[] = [];
  for (let r = 0; r < h; r++) rows.push(parseClue(lines[1 + r]));
  const cols: Clue[] = [];
  for (let c = 0; c < w; c++) cols.push(parseClue(lines[1 + h + c]));
  return { w, h, rows, cols };
}

function nodeBudget(p: Puzzle): number {
  // Hard work budgets (nodes), never wall-clock: the 60 s wall is shared by
  // all 10 puzzles and a run past it scores 0 on everything. Worst case here
  // is ~18,000 nodes total, ~15 s locally, with margin for a slower grader.
  const cells = p.w * p.h;
  if (cells <= 900) return 1500;
  if (cells <= 2500) return 2000;
  return 1200;
}

function main(): void {
  for (let k = 1; k <= 10; k++) {
    const id = 'i' + String(k).padStart(3, '0');
    const puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
    const sol = solvePuzzle(puzzle, nodeBudget(puzzle));
    const outDir = join(OUTPUT_DIR, id);
    mkdirSync(outDir, { recursive: true });
    const lines: string[] = [];
    for (let r = 0; r < puzzle.h; r++) {
      let s = '';
      for (let c = 0; c < puzzle.w; c++) s += sol[r * puzzle.w + c] === FILLED ? '#' : '.';
      lines.push(s);
    }
    writeFileSync(join(outDir, 'solution.txt'), lines.join('\n') + '\n', 'utf8');
  }
}

main();
