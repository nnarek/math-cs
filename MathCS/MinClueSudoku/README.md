# Minimum Clue 9×9 Sudoku (`MathCS.MinClueSudoku`)

Formalization of the classic **9×9 Sudoku Minimum Number of Clues Problem** in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`, `autoImplicit = false`):

What is the smallest number of given clues $k$ for which there exists a standard 9×9 Sudoku puzzle admitting a **unique** valid completion?

**Answer:** $\mathrm{minClues} = 17$.

For complete natural-language mathematical proofs (including the full 64-step deduction table), see `Proofs.md`.

## Summary of Main Results

| **Result** | **Lean Theorem** | **Status** |
| --- | --- | --- |
| Exact upper bound ($\mathrm{minClues} \le 17$) | `MinClueSudoku.minClues_le_17` | **Proved unconditionally** (zero `sorry`, zero axioms) |
| Uniqueness of explicit 17-clue puzzle | `MinClueSudoku.puzzle17_unique` | **Proved unconditionally** (64-step kernel-checked singles certificate) |
| Unavoidable-set hitting-set equivalence | `MinClueSudoku.unique_iff_hits_unavoidable` | **Proved unconditionally** (zero `sorry`, zero axioms) |
| Disjoint unavoidable-sets lower bound | `MinClueSudoku.clues_ge_card_disjoint_unavoidable` | **Proved unconditionally** (zero `sorry`, zero axioms) |
| Elementary lower bound ($\mathrm{minClues} \ge 8$) | `MinClueSudoku.minClues_ge_eight` | **Proved unconditionally** (digit-swap argument) |
| Symmetry-group & orbit invariance | `MinClueSudoku.sym_preserves_unique`, `gridEquiv_preserves_subpuzzle` | **Proved unconditionally** (zero `sorry`, zero axioms) |
| Orbit-reduction theorem | `MinClueSudoku.minClues_eq_17_of_orbit_hitting_set_bound` | **Proved unconditionally** (zero `sorry`, zero axioms) |
| Exact minimality ($\mathrm{minClues} = 17$, no 16-clue Sudoku) | `MinClueSudoku.minClues_eq_17`, `seventeen_is_minimal` | **Conditional on **`**McGuireTugemannCivarioTheorem**` (7.1M CPU-hr exhaustive orbit check) |

### Why McGuireTugemannCivarioTheorem Is Not Formally Proved Here

This project does not formally prove `McGuireTugemannCivarioTheorem` inside Lean 4. Instead, `Minimality.lean` proves the entire symmetry and unavoidable-set hitting-set reduction unconditionally (with zero `sorry` and zero axioms) and isolates the exhaustive 16-clue non-existence check as an explicit hypothesis.

No elementary or human-length analytical proof that $\mathrm{minClues} \ge 17$ is currently known. The only known proof is the computer-assisted proof by **Gary McGuire, Bastian Tugemann, and Gilles Civario (2014)** ([arXiv:1201.0749](https://arxiv.org/abs/1201.0749)), which exhausted all $5{,}472{,}730{,}538$ essentially different 9×9 Sudoku grids via hitting-set enumeration in approximately 7.1 million CPU-hours.

Reproducing that proof inside Lean 4 faces four major complications:

- **Computation and certificate scale:** Although the Lean code for a verified checker would only be roughly 2,000–5,000 lines, the search itself took ~7.1 million CPU-hours in hand-tuned C++. Even checking externally generated refutation certificates inside Lean (at just 1–10 KB per grid across 5.47 billion grids) would require 5 to 50+ terabytes of proof certificates.
- **Kernel reduction speed vs. native code:** Lean 4's kernel reduces terms interpretively, orders of magnitude slower than bitboard/SIMD C++. Using `native_decide` speeds up execution via compiled C, but it introduces the compiler trust axiom (`Lean.ofReduceBool`) and still lags specialized C++ bit-twiddling.
- **Proving completeness of the grid catalog:** Checking a list of 5,472,730,538 grids is not sufficient on its own; a formal proof must also prove that every valid 9×9 Sudoku grid is symmetry-equivalent to one of the enumerated representatives (formalizing the 416 top-band equivalence classes and minlex canonicalization without missing any valid completion).
- **Proving soundness of aggressive pruning and parallelization:** The original search was only feasible because of heavy algorithmic pruning (precomputing small unavoidable sets, dead-cell tracking during hitting-set branching, and invoking a fast solver only on surviving 16-clue candidates). Every pruning optimization must be proved sound in Lean, and the single-threaded Lean kernel would need to be sharded across thousands of parallel modules on a large compute cluster.

## Featured 17-Clue Witness (`puzzle17` → `solution17`)

The constructive upper bound uses the following 17-clue puzzle from Gordon Royle's catalog, which solves to a unique valid grid using **64 pure-singles steps** (36 naked singles, 22 row hidden singles, 3 column hidden singles, 3 box hidden singles) with zero backtracking:

`Puzzle (17 clues)              Unique Solution`

```
. . . | . . . | . 1 .          6 9 3 | 7 8 4 | 5 1 2
4 . . | . . . | . . .          4 8 7 | 5 1 2 | 9 3 6
. 2 . | . . . | . . .          1 2 5 | 9 6 3 | 8 7 4
------+-------+------          ------+-------+------
. . . | . 5 . | 4 . 7          9 3 2 | 6 5 1 | 4 8 7
. . 8 | . . . | 3 . .          5 6 8 | 2 4 7 | 3 9 1
. . 1 | . 9 . | . . .          7 4 1 | 3 9 8 | 6 2 5
------+-------+------          ------+-------+------
3 . . | 4 . . | 2 . .          3 1 9 | 4 7 5 | 2 6 8
. 5 . | 1 . . | . . .          8 5 6 | 1 2 9 | 7 4 3
. . . | 8 . 6 | . . .          2 7 4 | 8 3 6 | 1 5 9
```



## Directory Structure

`MathCS/MinClueSudoku/`

├── ProblemStatement.lean   # Grid, Puzzle, ValidGrid, Extends, UniqueSolution, minClues

├── UpperBounds.lean        # Verified singles checker, puzzle17, 64-step certificate, minClues_le_17

├── LowerBounds.lean        # Unavoidable sets, hitting-set equivalence, minClues_ge_eight, SudokuSym

├── Minimality.lean         # 8 ≤ minClues ≤ 17, orbit reduction, McGuireTugemannCivarioTheorem

├── Proofs.md               # Complete natural-language mathematical proofs and 64-step table

└── README.md               # Project overview and build instructions



## Building Locally

1. Ensure the root `MathCS.lean` imports the module:

`import MathCS.MinClueSudoku.ProblemStatement`

```
import MathCS.MinClueSudoku.UpperBounds
import MathCS.MinClueSudoku.LowerBounds
import MathCS.MinClueSudoku.Minimality
```



1. From the `MathCS/` project root (with Lean `v4.36.0` configured via `lean-toolchain`), run:

`lake build MathCS.MinClueSudoku`



## References

- G. McGuire, B. Tugemann, and G. Civario, *"There Is No 16-Clue Sudoku: Solving the Sudoku Minimum Number of Clues Problem via Hitting Set Enumeration"*, *Experimental Mathematics* 23(2): 190–217 (2014), [arXiv:1201.0749](https://arxiv.org/abs/1201.0749).
- B. Felgenhauer and F. Jarvis, *"Enumerating possible Sudoku grids"* (2005) — $6{,}670{,}903{,}752{,}021{,}072{,}936{,}960$ valid 9×9 grids.
- E. Russell and F. Jarvis, *"Mathematics of Sudoku II"* (2006) — $5{,}472{,}730{,}538$ essentially different grids modulo the symmetry group of order $1{,}218{,}998{,}108{,}160$.
- G. Royle, Catalog of 17-clue Sudoku puzzles.
