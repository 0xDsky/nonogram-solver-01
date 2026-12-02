# Nonogram Solver

One program (`main.ts`, Node 22, no dependencies) that solves all 10 nonogram
instances of a set in a single run: exact line solving by forward/backward DP
over block placements, constraint propagation to a fixpoint, then depth-first
search branching on the most constrained line's placements. Deterministic:
budgets are counted in search nodes, never wall-clock time.

Run: `node main.ts` — reads `/input/i001..i010/puzzle.txt`, writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row).
