# nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/mustap1/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/mustap1/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

Nonogram solver for make.fun's nonogram solver bounty: one program answers all
10 puzzles of a set in a single run. Local grade on the practice set:
**600,000 / 1,000,000** (solves the six puzzles up to 49x40; the four 60-70
puzzles are left unsolved), in ~17s of the 60s wall budget, deterministic.

## Run it

```sh
node main.ts
```

It reads `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and writes
`/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`). Grade it locally with
the competition kit:

```sh
node cli/makefun.mjs grade-local --kit <kit-dir> --bot . --driver process
```

## How it works

- **Exact DP line solver:** for each row/column, forward/backward dynamic
  programming over the clue blocks computes, per cell, whether it can be
  filled and whether it can be empty in some valid completion given the known
  cells; cells forced one way are fixed. Propagated to a fixed point over all
  lines.
- **Fully probing:** every unknown cell is tried both ways; a value that
  contradicts is ruled out, and cells both trials agree on are kept. Probing
  is what makes the medium puzzles solvable at all — plain line solving +
  backtracking cannot finish them, and line solving alone leaves 1,874 of
  1,892 cells unknown on the 44x43 puzzle.
- **Backtracking search:** depth-first search over the most constrained
  lines, branching on the unknown cell whose combined row/column fill
  probability (forward-backward placement counting) is most extreme, trying
  the likelier value first.
- **Budgets in work, never clock:** every search budget is counted in line
  solves (a global cap of 800,000 for the whole set), so two executions write
  byte-identical outputs. Every puzzle always gets a valid-format answer, so
  the entry always passes.

## Honest limits

The four 60-70 puzzles resist every search tried here (cell DFS, row
placement DFS, probing + DFS with naive and marginal-guided branching, bounded
and root-only probing) within millions of work units — the kit's own reference
search fails them too. The entry banks the six solvable puzzles and spends
only a bounded effort on the big four.

<sub>Entered on [make.fun](https://make.fun/?ref=nryxz2b5&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
