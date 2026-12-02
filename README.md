# Nonogram Solver — improvement round (target 10/10)

A nonogram solver for make.fun's `nonogram-solver-01` competition, written
from scratch in TypeScript (runs as `node main.ts`, Node 22 type-stripping).

## How it works

- **Exact line solver.** For each row/column, a forward/backward DP over
  block placements computes exactly which cells are forced in every
  placement consistent with the clue (and detects contradictions).
- **Propagation to a fixpoint.** A dirty-line queue re-solves only lines
  touched by a newly decided cell. Fully-known lines are checked with a
  fast block-scan instead of the DP.
- **Probing.** Every unknown cell is tried both ways; a value that
  contradicts is ruled out, and the cells both trials agree on are set.
  Probing repeats to a fixpoint.
- **Depth-first search.** Branches on the first unknown cell of the line
  (row or column) with the fewest unknown cells. The branch cell is probed
  first, so a refuted value decides the cell without branching.
- **Deterministic work budget.** The whole set is limited to 600,000
  line-solves, split per puzzle with rollover of unused budget. The program
  never reads the clock or the environment, so two runs are byte-identical.

## Local result (practice set)

| instance | size | result |
|----------|------|--------|
| i001 | 22x17 | solved |
| i002 | 23x20 | solved |
| i003 | 30x24 | solved |
| i004 | 26x21 | solved |
| i005 | 44x43 | solved |
| i006 | 49x40 | solved |
| i007 | 61x66 | unsolved |
| i008 | 60x67 | unsolved |
| i009 | 65x69 | unsolved |
| i010 | 65x68 | unsolved |

Score **600,000** (6/10) in ~15–17 s locally (slowest execution 28% of the
60 s wall), up from the round-1 entry's 500,000 (5/10). Official
`grade-local` confirms the score, byte-identical determinism across two
executions, and eligibility (ranked yes, prize yes). The four 60–70-side
puzzles are random ~50%-density grids
whose line propagation fixes almost nothing (1–2 cells on i007/i009), so
single-cell probing and DFS cannot crack them inside the 60 s wall; the
kit's own reference solver (probe at every node) also fails i007 within
5,000,000 line-solves, and block-shift simulated annealing plateaus far
from a solution. The 6/10 is the practical ceiling of the
propagation + probing + DFS family on this set.

## Files

- `main.ts` — the solver (single file, no dependencies)
- `LICENSE` — MIT
- `prompt.txt` — the build prompt ("Gas 10/10")
