// Nonogram solver — written from scratch for make.fun nonogram-solver-01.
// Approach:
//   1. Exact line solving by forward/backward DP over block placements.
//   2. Constraint propagation to a fixpoint (dirty-line queue).
//   3. Probing: for an unknown cell, try both values with propagation; a
//      contradiction fixes the opposite value, and cells decided the same
//      way in both branches are fixed too (intersection, computed only over
//      cells that actually changed).
//   4. Depth-first search branching on single cells; at every node the
//      branch cell is probed first, so a wrong guess is often refuted
//      without branching, and the more constraining value is tried first.
// Deterministic: all budgets are counted in work units (line solves), never
// wall-clock time, so two runs produce byte-identical output. Budgets are
// per-puzzle with rollover, so one hard puzzle cannot starve the rest.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Total work budget for the whole run, counted in line solves.
const GLOBAL_WORK = 600000;
let workUsed = 0;
let workCap = 0;
let aborted = false;

function spend(n: number): boolean {
  workUsed += n;
  if (workUsed > workCap) {
    aborted = true;
    return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Line solver. clues: block lengths. known: Int8Array length n.
// Returns false on contradiction, otherwise fills `out` with forced values.
// Scratch buffers are module-level and reused to avoid allocation.
// ---------------------------------------------------------------------------
let fwdBuf = new Uint8Array(0);
let bwdBuf = new Uint8Array(0);
let prefEmptyBuf = new Uint8Array(0);

function ensureScratch(m: number, n: number): void {
  const need = (m + 1) * (n + 1);
  if (fwdBuf.length < need) {
    fwdBuf = new Uint8Array(need * 2);
    bwdBuf = new Uint8Array(need * 2);
  }
  if (prefEmptyBuf.length < n + 1) prefEmptyBuf = new Uint8Array((n + 1) * 2);
}

function solveLine(
  clues: number[],
  known: Int8Array,
  n: number,
  out: Int8Array,
): boolean {
  const m = clues.length;
  ensureScratch(m, n);
  const stride = n + 1;
  const fwd = fwdBuf;
  const bwd = bwdBuf;
  const pref = prefEmptyBuf;
  pref[0] = 0;
  for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (known[i] === EMPTY ? 1 : 0);

  // fwd[k][i]: first k blocks fit in cells [0, i).
  fwd[0] = 1;
  for (let i = 1; i <= n; i++) fwd[i] = fwd[i - 1] && known[i - 1] !== FILLED ? 1 : 0;
  for (let k = 1; k <= m; k++) {
    const len = clues[k - 1]!;
    const base = k * stride;
    const prevBase = (k - 1) * stride;
    fwd[base] = 0;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (known[i - 1] !== FILLED && fwd[base + i - 1]) v = 1;
      if (!v && i >= len) {
        const s = i - len;
        if (pref[i] - pref[s] === 0) {
          if (s === 0) {
            if (fwd[prevBase]) v = 1;
          } else if (known[s - 1] !== FILLED && fwd[prevBase + s - 1]) {
            v = 1;
          }
        }
      }
      fwd[base + i] = v;
    }
  }
  if (!fwd[m * stride + n]) return false;

  // bwd[k][i]: last k blocks fit in cells [i, n).
  bwd[n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    bwd[i] = bwd[i + 1] && known[i] !== FILLED ? 1 : 0;
  }
  for (let k = 1; k <= m; k++) {
    const len = clues[m - k]!;
    const base = k * stride;
    const prevBase = (k - 1) * stride;
    bwd[base + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (known[i] !== FILLED && bwd[base + i + 1]) v = 1;
      if (!v && i + len <= n && pref[i + len] - pref[i] === 0) {
        if (i + len === n) {
          if (k === 1) v = 1;
        } else if (known[i + len] !== FILLED && bwd[prevBase + i + len + 1]) {
          v = 1;
        }
      }
      bwd[base + i] = v;
    }
  }

  for (let j = 0; j < n; j++) {
    if (known[j] === FILLED) {
      out[j] = FILLED;
      continue;
    }
    if (known[j] === EMPTY) {
      out[j] = EMPTY;
      continue;
    }
    let canEmpty = false;
    for (let k = 0; k <= m; k++) {
      if (fwd[k * stride + j] && bwd[(m - k) * stride + j + 1]) {
        canEmpty = true;
        break;
      }
    }
    let canFilled = false;
    for (let b = 0; b < m && !canFilled; b++) {
      const len = clues[b]!;
      const lo = Math.max(0, j - len + 1);
      const hi = Math.min(j, n - len);
      for (let s = lo; s <= hi; s++) {
        if (pref[s + len] - pref[s] !== 0) continue;
        let beforeOk: boolean;
        if (s === 0) beforeOk = fwd[b * stride] === 1;
        else beforeOk = known[s - 1] !== FILLED && fwd[b * stride + s - 1] === 1;
        if (!beforeOk) continue;
        let afterOk: boolean;
        if (s + len === n) afterOk = b === m - 1;
        else {
          afterOk =
            known[s + len] !== FILLED &&
            bwd[(m - b - 1) * stride + s + len + 1] === 1;
        }
        if (afterOk) {
          canFilled = true;
          break;
        }
      }
    }
    if (canFilled && !canEmpty) out[j] = FILLED;
    else if (canEmpty && !canFilled) out[j] = EMPTY;
    else if (!canFilled && !canEmpty) return false;
    else out[j] = UNKNOWN;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Puzzle state + propagation.
// propagateGrid works on any grid so probes can run it on scratch copies.
// dirtyRows/dirtyCols: lines to (re)solve first; null means all lines.
// lastChanged lists the cells this call decided (for cheap intersection).
// ---------------------------------------------------------------------------
interface Puzzle {
  w: number;
  h: number;
  rowClues: number[][];
  colClues: number[][];
  grid: Int8Array;
}

let lineKnownBuf = new Int8Array(128);
let lineForcedBuf = new Int8Array(128);
let lastChanged: number[] = [];
// Reusable scratch for propagateGrid (never nested, so sharing is safe).
let propRowQ: number[] = [];
let propColQ: number[] = [];
let propRowDirty = new Uint8Array(0);
let propColDirty = new Uint8Array(0);
let markBuf = new Int32Array(0);
let rowMarkBuf = new Int32Array(0);
let colMarkBuf = new Int32Array(0);
let markGen = 1;

function growMark(n: number): void {
  if (markBuf.length < n) markBuf = new Int32Array(n * 2);
}
function growRowMark(n: number): void {
  if (rowMarkBuf.length < n) rowMarkBuf = new Int32Array(n * 2);
}
function growColMark(n: number): void {
  if (colMarkBuf.length < n) colMarkBuf = new Int32Array(n * 2);
}

// Fast check: a fully-known line's actual block lengths equal the clue.
function lineMatchesClue(line: Int8Array, n: number, clue: number[]): boolean {
  let bi = 0;
  let run = 0;
  for (let i = 0; i < n; i++) {
    if (line[i] === FILLED) {
      run++;
    } else if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= clue.length || clue[bi] !== run) return false;
    bi++;
  }
  return bi === clue.length;
}

function growLineBufs(n: number): void {
  if (lineKnownBuf.length < n) {
    const sz = Math.max(n, lineKnownBuf.length * 2);
    lineKnownBuf = new Int8Array(sz);
    lineForcedBuf = new Int8Array(sz);
  }
}

function propagateGrid(
  grid: Int8Array,
  p: Puzzle,
  dirtyRows: number[] | null,
  dirtyCols: number[] | null,
): boolean {
  const { w, h } = p;
  lastChanged.length = 0;
  if (propRowDirty.length < h) propRowDirty = new Uint8Array(h * 2);
  if (propColDirty.length < w) propColDirty = new Uint8Array(w * 2);
  const rowDirty = propRowDirty;
  const colDirty = propColDirty;
  rowDirty.fill(0, 0, h);
  colDirty.fill(0, 0, w);
  const rowQ = propRowQ;
  const colQ = propColQ;
  rowQ.length = 0;
  colQ.length = 0;
  if (dirtyRows === null) {
    for (let r = 0; r < h; r++) {
      rowQ.push(r);
      rowDirty[r] = 1;
    }
  } else {
    for (const r of dirtyRows) {
      if (!rowDirty[r]) {
        rowDirty[r] = 1;
        rowQ.push(r);
      }
    }
  }
  if (dirtyCols === null) {
    for (let c = 0; c < w; c++) {
      colQ.push(c);
      colDirty[c] = 1;
    }
  } else {
    for (const c of dirtyCols) {
      if (!colDirty[c]) {
        colDirty[c] = 1;
        colQ.push(c);
      }
    }
  }
  let rq = 0;
  let cq = 0;
  while (rq < rowQ.length || cq < colQ.length) {
    while (rq < rowQ.length) {
      const r = rowQ[rq++]!;
      rowDirty[r] = 0;
      const clues = p.rowClues[r]!;
      growLineBufs(w);
      const known = lineKnownBuf;
      const forced = lineForcedBuf;
      let unk = 0;
      for (let c = 0; c < w; c++) {
        known[c] = grid[r * w + c]!;
        if (known[c] === UNKNOWN) unk++;
      }
      if (unk === 0) {
        if (!lineMatchesClue(known, w, clues)) return false;
        continue;
      }
      if (!spend(1)) return false;
      if (!solveLine(clues, known, w, forced)) return false;
      for (let c = 0; c < w; c++) {
        const f = forced[c]!;
        if (f !== UNKNOWN && grid[r * w + c] === UNKNOWN) {
          grid[r * w + c] = f;
          lastChanged.push(r * w + c);
          if (!colDirty[c]) {
            colDirty[c] = 1;
            colQ.push(c);
          }
        }
      }
    }
    while (cq < colQ.length) {
      const c = colQ[cq++]!;
      colDirty[c] = 0;
      const clues = p.colClues[c]!;
      growLineBufs(h);
      const known = lineKnownBuf;
      const forced = lineForcedBuf;
      let unk = 0;
      for (let r = 0; r < h; r++) {
        known[r] = grid[r * w + c]!;
        if (known[r] === UNKNOWN) unk++;
      }
      if (unk === 0) {
        if (!lineMatchesClue(known, h, clues)) return false;
        continue;
      }
      if (!spend(1)) return false;
      if (!solveLine(clues, known, h, forced)) return false;
      for (let r = 0; r < h; r++) {
        const f = forced[r]!;
        if (f !== UNKNOWN && grid[r * w + c] === UNKNOWN) {
          grid[r * w + c] = f;
          lastChanged.push(r * w + c);
          if (!rowDirty[r]) {
            rowDirty[r] = 1;
            rowQ.push(r);
          }
        }
      }
    }
  }
  return true;
}

function isSolved(p: Puzzle): boolean {
  for (let i = 0; i < p.grid.length; i++) if (p.grid[i] === UNKNOWN) return false;
  return true;
}

function countUnknown(grid: Int8Array): number {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Probe one cell on the puzzle's grid: try both values with propagation.
// Returns 'filled' | 'empty' if one value contradicts, 'both' if both
// survive (applying their intersection to the grid), or 'abort' on budget
// exhaustion. probeFixed is set to how many cells the intersection fixed.
let probeFixed = 0;

function probeCell(p: Puzzle, idx: number): 'filled' | 'empty' | 'both' | 'abort' {
  const { w, grid } = p;
  const r = Math.floor(idx / w);
  const c = idx % w;
  probeFixed = 0;
  const gF = grid.slice();
  gF[idx] = FILLED;
  const okF = propagateGrid(gF, p, [r], [c]);
  if (!okF && aborted) return 'abort';
  if (!okF) return 'empty';
  const changedF = lastChanged.slice();
  const gE = grid.slice();
  gE[idx] = EMPTY;
  const okE = propagateGrid(gE, p, [r], [c]);
  if (!okE && aborted) return 'abort';
  if (!okE) return 'filled';
  const changedE = lastChanged;
  // Intersection over cells changed in both branches.
  if (changedF.length > 0 && changedE.length > 0) {
    growMark(p.grid.length);
    growRowMark(p.h);
    growColMark(p.w);
    markGen++;
    for (const j of changedE) markBuf[j] = markGen;
    const dirtyR: number[] = [];
    const dirtyC: number[] = [];
    markGen++;
    for (const j of changedF) {
      if (markBuf[j] === markGen - 1 && gF[j] === gE[j]) {
        grid[j] = gF[j];
        probeFixed++;
        const rr = Math.floor(j / w);
        const cc = j % w;
        if (rowMarkBuf[rr] !== markGen) {
          rowMarkBuf[rr] = markGen;
          dirtyR.push(rr);
        }
        if (colMarkBuf[cc] !== markGen) {
          colMarkBuf[cc] = markGen;
          dirtyC.push(cc);
        }
      }
    }
    if (dirtyR.length > 0) {
      if (!propagateGrid(grid, p, dirtyR, dirtyC)) {
        return aborted ? 'abort' : 'both';
      }
    }
  }
  return 'both';
}

// One probing round over unknown cells, most-constrained lines first.
// Returns true if any cell was fixed.
function probeRound(p: Puzzle): boolean {
  const { w, h, grid } = p;
  const rowU = new Int32Array(h);
  for (let r = 0; r < h; r++) {
    for (let c = 0; c < w; c++) if (grid[r * w + c] === UNKNOWN) rowU[r]++;
  }
  const rows = [...Array(h).keys()].sort((a, b) => rowU[a]! - rowU[b]!);
  let fixed = false;
  for (const r of rows) {
    for (let c = 0; c < w; c++) {
      if (aborted) return fixed;
      const idx = r * w + c;
      if (grid[idx] !== UNKNOWN) continue;
      const res = probeCell(p, idx);
      if (res === 'abort') return fixed;
      if (res === 'filled' || res === 'empty') {
        grid[idx] = res === 'filled' ? FILLED : EMPTY;
        fixed = true;
        if (!propagateGrid(grid, p, [r], [c])) return fixed;
      } else if (res === 'both') {
        // Intersection may have fixed cells; probeCell already propagated.
        if (probeFixed > 0) fixed = true;
      }
    }
  }
  return fixed;
}

function probeToFixpoint(p: Puzzle): void {
  for (let round = 0; round < 12; round++) {
    if (aborted || isSolved(p)) return;
    const before = countUnknown(p.grid);
    if (!probeRound(p)) return;
    if (countUnknown(p.grid) === before) return;
  }
}

// The unknown cell to branch on: the first unknown cell of the line
// (row or column) with the fewest unknown cells.
function pickBranchCell(p: Puzzle): number {
  const { w, h, grid } = p;
  let best = -1;
  let bestCount = Infinity;
  for (let r = 0; r < h; r++) {
    let n = 0;
    let first = -1;
    for (let c = 0; c < w; c++) {
      if (grid[r * w + c] === UNKNOWN) {
        n++;
        if (first < 0) first = r * w + c;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let c = 0; c < w; c++) {
    let n = 0;
    let first = -1;
    for (let r = 0; r < h; r++) {
      if (grid[r * w + c] === UNKNOWN) {
        n++;
        if (first < 0) first = r * w + c;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// DFS; assumes p.grid is at a propagation fixpoint on entry.
function dfs(p: Puzzle): boolean {
  if (aborted) return false;
  if (isSolved(p)) return true;
  const cell = pickBranchCell(p);
  if (cell < 0) return true;
  const r = Math.floor(cell / p.w);
  const c = cell % p.w;
  // Probe the branch cell first: a refuted value decides the cell outright.
  const res = probeCell(p, cell);
  if (res === 'abort') return false;
  if (res === 'filled' || res === 'empty') {
    p.grid[cell] = res === 'filled' ? FILLED : EMPTY;
    if (!propagateGrid(p.grid, p, [r], [c])) return false;
    return dfs(p);
  }
  // Both survive: branch, trying the value whose probe fixed more cells
  // first is approximated by FILLED first (density near half); keep the
  // order fixed for determinism.
  for (const v of [FILLED, EMPTY]) {
    if (aborted) return false;
    const saved = p.grid.slice();
    p.grid[cell] = v;
    if (propagateGrid(p.grid, p, [r], [c])) {
      if (isSolved(p)) return true;
      if (dfs(p)) return true;
    }
    p.grid.set(saved);
    if (aborted) return false;
  }
  return false;
}

function solvePuzzle(p: Puzzle, puzzlesLeft: number): boolean {
  aborted = false;
  workCap = workUsed + Math.floor((GLOBAL_WORK - workUsed) / puzzlesLeft);
  if (!propagateGrid(p.grid, p, null, null)) return false;
  if (isSolved(p)) return true;
  probeToFixpoint(p);
  if (aborted) return false;
  if (isSolved(p)) return true;
  return dfs(p) && isSolved(p);
}

// ---------------------------------------------------------------------------
// Driver.
// ---------------------------------------------------------------------------
function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [w, h] = lines[0]!.trim().split(/\s+/).map(Number);
  const rowClues: number[][] = [];
  const colClues: number[][] = [];
  let idx = 1;
  for (let r = 0; r < h!; r++, idx++) {
    const t = (lines[idx] ?? '').trim();
    rowClues.push(t === '' || t === '0' ? [] : t.split(/\s+/).map(Number));
  }
  for (let c = 0; c < w!; c++, idx++) {
    const t = (lines[idx] ?? '').trim();
    colClues.push(t === '' || t === '0' ? [] : t.split(/\s+/).map(Number));
  }
  return { w: w!, h: h!, rowClues, colClues, grid: new Int8Array(w! * h!) };
}

function main(): void {
  const ids = readdirSync(INPUT).sort();
  const total = ids.length;
  ids.forEach((id, i) => {
    const text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8');
    const p = parsePuzzle(text);
    solvePuzzle(p, total - i);
    const rows: string[] = [];
    for (let r = 0; r < p.h; r++) {
      let line = '';
      for (let c = 0; c < p.w; c++) {
        line += p.grid[r * p.w + c] === FILLED ? '#' : '.';
      }
      rows.push(line);
    }
    mkdirSync(join(OUTPUT, id), { recursive: true });
    writeFileSync(join(OUTPUT, id, 'solution.txt'), rows.join('\n') + '\n');
  });
}

main();
