# Nonogram Solver — make.fun bounty entry

[![make.fun bounty](https://img.shields.io/badge/make.fun-nonogram--solver--01--run--20261202-blue)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)
[![Node.js](https://img.shields.io/badge/Node.js-22-green)](https://nodejs.org/)

Entry for the [make.fun bounty **nonogram-solver-01-run-20261202**](https://make.fun/bounty/nonogram-solver-01-run-20261202) — "Build the best nonogram solver". Pool $150, Top-50 paid zone.

## What it does

Solves a whole set of nonogram instances (one `puzzle.txt` per instance under `/input/<id>/`) and writes `/output/<id>/solution.txt` for each — one line per row, `#` filled / `.` empty.

## Method (hybrid, three phases)

1. **Exact line deduction (DP)** — a dynamic-programming line solver enumerates placements exactly; propagation is incremental (only dirtied lines are re-solved).
2. **Belief-propagation decimation** — cavity-corrected BP (25 rounds cold, then 5 warm) polarizes most cells to ≥0.99 certainty; they are fixed in batches of ≤40 most-certain cells, with snapshots of the decided set at batches 5/10/15/20/30.
3. **DFS search from snapshots** — on contradiction, depth-first search from a snapshot with probing as the settle step (every unknown cell tried both ways; a value that contradicts is ruled out) and MRV line-placement branching. Each snapshot gets its own work budget, so an exhausted snapshot never starves the next one. A format-valid fallback grid is always written, so every instance is answered.

All budgets are **work counters** (line-solve units), never wall-clock — no randomness, no network. Two runs write byte-identical output.

## Results

| Check | Result |
|---|---|
| Practice set (kit scorer) | **1,000,000 / 1,000,000** — 10/10 instances, every clue satisfied |
| Practice wall time | ~17 s (limit 60 s) |
| Determinism 2× | byte-identical outputs |
| Fuzz (100 freshly drawn puzzles, kit generator tiers) | ~90/100 solved, avg score ~910,000 |
| Repo size | 25 KB (limit 1,048,576 B) |

## Run

```bash
node main.ts
```

Reads `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`), writes `/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`). Node.js 22+, standard library only.

## License

MIT — see [LICENSE](LICENSE).
