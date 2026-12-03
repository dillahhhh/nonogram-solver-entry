# Nonogram Solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver for the make.fun
`nonogram-solver-01-run-20261202` bounty. One run answers all 10
instances of a set: it reads each `puzzle.txt` under `/input/<id>/` and
writes the solved grid to `/output/<id>/solution.txt`.

## How it works

1. **Exact line solving.** For every row and column, a forward/backward
   dynamic program over its block clues finds the cells every consistent
   placement agrees on (and detects contradictions). Propagated to a
   fixed point over dirty lines only, with all scratch tables reused.
2. **Probing.** Every still-unknown cell is tried both ways (on a copy,
   propagated from that cell's row and column only). A value that
   contradicts is ruled out; cells both trials agree on are set. Cells
   are tried most-constrained first, and the phase is capped in line
   solves, so it can never overrun the wall.
3. **Belief propagation + decimation (puzzles with side > 30).**
   Each row/column is a factor; a weighted counting DP (log-space
   forward/backward, cavity subtraction so no message is counted
   twice) gives per-cell log-odds. The most confident cells
   (|log-odds| > 5, up to 100 per round) are fixed, line solving
   propagates, and beliefs are recomputed — up to 40 rounds. This
   fixes ~97% of the cells on 60×70 puzzles, where plain search
   thrashes. The small remainder is finished by a belief-ordered
   depth-first search (value order by belief, capped nodes), and
   every claimed solution is re-verified against all clues.
4. **Depth-first search.** Branches on a cell of the most-constrained
   line, value order by that line's placement marginals, with a
   failed-literal check on the branch cell and deterministic restarts
   (fixed seeds, jittered value order). Used for small puzzles and as
   a fallback when belief propagation fails.

Everything is budgeted in work units (line solves, nodes, trials,
belief-propagation rounds), never in wall-clock time, so two runs
write identical bytes. A puzzle that resists all phases is still
answered in the stated format (unknown cells written `.`), so the
run always passes the gate.

## Results (practice set, local, Node 22, `--driver process`)

- **Score 900,000** — 9 of 10 instances solved (v1 scored 600,000;
  house baseline line-guess 1.0.0 scores 200,000 on the same set).
  Only i008 (60×67) resists.
- Wall time about **38 s** per run for the whole set (budget 60 s);
  two runs are byte-identical.

On two freshly drawn sets (kit generator, new seeds) it scores
900,000 (27 s) and 800,000 (39 s), against 600,000 and 400,000 for
v1 on the same sets — so it generalises rather than fitting the
practice set, and never scores below v1.

## Run it

```bash
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` is plain JavaScript in a `.ts` file (Node 22 strips types
natively); it uses only Node's built-in modules and runs with no
install step and no network.
