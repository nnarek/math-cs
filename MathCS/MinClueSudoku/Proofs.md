# Natural-Language Proofs: Minimum Clue 9×9 Sudoku Problem ($\mathrm{minClues} = 17$)

This document provides the complete natural-language mathematical proofs accompanying the Lean 4 formalization in `MathCS/MinClueSudoku/` (`ProblemStatement.lean`, `UpperBounds.lean`, `LowerBounds.lean`, and `Minimality.lean`).

## 1. Problem Statement and Formal Definitions

Let $\mathcal{I} = {0, 1, \dots, 8}$ denote both the set of row/column coordinates and the set of 9 digits (with $0, \dots, 8$ corresponding to human digits $1, \dots, 9$). The 9×9 Sudoku board is $\mathcal{C} = \mathcal{I} \times \mathcal{I}$.

- **Completed grid**: A function $G : \mathcal{C} \to \mathcal{I}$ is a **valid Sudoku grid** (`ValidGrid G`) if:
  1. For every row $r \in \mathcal{I}$, the map $c \mapsto G(r, c)$ is a bijection.
  1. For every column $c \in \mathcal{I}$, the map $r \mapsto G(r, c)$ is a bijection.
  1. For every 3×3 box $(b_r, b_c) \in {0,1,2}^2$, the map $(dr, dc) \mapsto G(3 b_r + dr, 3 b_c + dc)$ is a bijection.
- **Partial puzzle**: A function $P : \mathcal{C} \to \mathcal{I} \cup {\bot}$ (`Cell → Option Digit`). Its **clue set** is $C(P) = {(r, c) \in \mathcal{C} : P(r, c) \neq \bot}$, and its **clue count** is $|C(P)|$.
- **Extension & uniqueness**: A grid $G$ **extends** $P$ if $G(r, c) = d$ whenever $P(r, c) = d$. A puzzle $P$ has a **unique solution** $G$ if $G$ is valid, $G$ extends $P$, and every valid grid $G'$ extending $P$ satisfies $G' = G$.
- **Minimum clue number**: $$\mathrm{minClues} := \min { k \in \mathbb{N} : \exists P \text{ with } |C(P)| = k \text{ having a unique valid solution} }.$$

Because any valid grid (e.g., the canonical band-shifted grid $G_0(r, c) = (3r + \lfloor r/3 \rfloor + c) \bmod 9$) trivially yields an 81-clue uniquely solvable puzzle, the set is non-empty and $\mathrm{minClues} \le 81$ is well-defined.

## 2. Constructive Proof of the Exact Upper Bound ($\mathrm{minClues} \le 17$)

### Theorem 2.1 (Existence of a Uniquely Solvable 17-Clue Sudoku)

There exists a 9×9 Sudoku puzzle $P_{17}$ with exactly $17$ clues that admits a unique valid completion $G_{17}$. Consequently, $\mathrm{minClues} \le 17$.

**Proof.** Consider the following 17-clue puzzle $P_{17}$ (from Gordon Royle's catalog of 17-clue Sudokus, written with 1-indexed digits $1\text{--}9$):

`. . . | . . . | . 1 .`

```
4 . . | . . . | . . .
. 2 . | . . . | . . .
------+-------+------
. . . | . 5 . | 4 . 7
. . 8 | . . . | 3 . .
. . 1 | . 9 . | . . .
------+-------+------
3 . . | 4 . . | 2 . .
. 5 . | 1 . . | . . .
. . . | 8 . 6 | . . .
```



Counting the non-blank entries directly gives $|C(P_{17})| = 1 + 1 + 1 + 3 + 2 + 2 + 3 + 2 + 2 = 17$.

Now consider the completed grid $G_{17}$:

`6 9 3 | 7 8 4 | 5 1 2`

```
4 8 7 | 5 1 2 | 9 3 6
1 2 5 | 9 6 3 | 8 7 4
------+-------+------
9 3 2 | 6 5 1 | 4 8 7
5 6 8 | 2 4 7 | 3 9 1
7 4 1 | 3 9 8 | 6 2 5
------+-------+------
3 1 9 | 4 7 5 | 2 6 8
8 5 6 | 1 2 9 | 7 4 3
2 7 4 | 8 3 6 | 1 5 9
```



1. **Validity and extension**: Direct inspection verifies that every row, column, and 3×3 box of $G_{17}$ is a permutation of ${1, \dots, 9}$, and every one of the 17 clues of $P_{17}$ matches $G_{17}$.
1. **Uniqueness via 64 pure-singles deductions**: Let $G$ be *any* valid Sudoku grid extending $P_{17}$. We apply two elementary sound inference rules:
  - **Naked single**: If all 8 digits other than $v$ already appear in peers (same row, column, or 3×3 box) of cell $(r, c)$, then $G(r, c)$ cannot equal any of those 8 digits by injectivity of rows, columns, and boxes, so $G(r, c) = v$.
  - **Hidden single (row / column / 3×3 box)**: By surjectivity of each house, digit $v$ must appear somewhere in the house. If every other cell in that house is either already fixed to a digit $\neq v$ or has a peer already containing $v$, then $G(r, c) = v$ is forced.

Applying the following 64 forced steps sequentially (1-indexed `(row, col)` and digit `1..9`) determines every empty cell of $G$ uniquely without any case-splitting or backtracking:

| **Step** | **Cell **`**(r, c)**` | **Forced Digit** | **Rule** |
| --- | --- | --- | --- |
| 1 | `(7, 5)` | `7` | Naked single |
| 2 | `(4, 6)` | `1` | Hidden single (row) |
| 3 | `(4, 8)` | `8` | Hidden single (row) |
| 4 | `(5, 9)` | `1` | Hidden single (row) |
| 5 | `(6, 6)` | `8` | Hidden single (row) |
| 6 | `(6, 2)` | `4` | Hidden single (row) |
| 7 | `(6, 4)` | `3` | Hidden single (row) |
| 8 | `(6, 1)` | `7` | Hidden single (row) |
| 9 | `(7, 2)` | `1` | Hidden single (row) |
| 10 | `(2, 5)` | `1` | Hidden single (row) |
| 11 | `(3, 1)` | `1` | Hidden single (row) |
| 12 | `(7, 9)` | `8` | Hidden single (row) |
| 13 | `(8, 1)` | `8` | Hidden single (row) |
| 14 | `(9, 7)` | `1` | Hidden single (row) |
| 15 | `(5, 1)` | `5` | Hidden single (3×3 box) |
| 16 | `(5, 8)` | `9` | Hidden single (3×3 box) |
| 17 | `(5, 2)` | `6` | Naked single |
| 18 | `(4, 4)` | `6` | Hidden single (row) |
| 19 | `(1, 1)` | `6` | Hidden single (column) |
| 20 | `(3, 5)` | `6` | Hidden single (column) |
| 21 | `(3, 7)` | `8` | Hidden single (row) |
| 22 | `(2, 2)` | `8` | Hidden single (row) |
| 23 | `(1, 5)` | `8` | Hidden single (row) |
| 24 | `(5, 5)` | `4` | Hidden single (column) |
| 25 | `(7, 6)` | `5` | Hidden single (3×3 box) |
| 26 | `(7, 8)` | `6` | Naked single |
| 27 | `(7, 3)` | `9` | Naked single |
| 28 | `(9, 1)` | `2` | Naked single |
| 29 | `(4, 1)` | `9` | Naked single |
| 30 | `(4, 2)` | `3` | Naked single |
| 31 | `(4, 3)` | `2` | Naked single |
| 32 | `(9, 2)` | `7` | Naked single |
| 33 | `(1, 2)` | `9` | Naked single |
| 34 | `(9, 3)` | `4` | Naked single |
| 35 | `(8, 3)` | `6` | Naked single |
| 36 | `(9, 5)` | `3` | Naked single |
| 37 | `(8, 5)` | `2` | Naked single |
| 38 | `(8, 6)` | `9` | Naked single |
| 39 | `(8, 7)` | `7` | Naked single |
| 40 | `(1, 7)` | `5` | Naked single |
| 41 | `(6, 7)` | `6` | Naked single |
| 42 | `(2, 7)` | `9` | Naked single |
| 43 | `(9, 8)` | `5` | Naked single |
| 44 | `(6, 8)` | `2` | Naked single |
| 45 | `(6, 9)` | `5` | Naked single |
| 46 | `(9, 9)` | `9` | Naked single |
| 47 | `(2, 9)` | `6` | Hidden single (row) |
| 48 | `(3, 4)` | `9` | Hidden single (row) |
| 49 | `(3, 3)` | `5` | Hidden single (row) |
| 50 | `(2, 4)` | `5` | Hidden single (row) |
| 51 | `(2, 6)` | `2` | Hidden single (row) |
| 52 | `(1, 4)` | `7` | Naked single |
| 53 | `(1, 3)` | `3` | Naked single |
| 54 | `(1, 6)` | `4` | Naked single |
| 55 | `(1, 9)` | `2` | Naked single |
| 56 | `(2, 3)` | `7` | Naked single |
| 57 | `(2, 8)` | `3` | Naked single |
| 58 | `(3, 6)` | `3` | Naked single |
| 59 | `(3, 9)` | `4` | Naked single |
| 60 | `(3, 8)` | `7` | Naked single |
| 61 | `(5, 4)` | `2` | Naked single |
| 62 | `(5, 6)` | `7` | Naked single |
| 63 | `(8, 8)` | `4` | Naked single |
| 64 | `(8, 9)` | `3` | Naked single |

After step 64, all 81 cells of $G$ are fixed and agree pointwise with $G_{17}$, so $G = G_{17}$. Hence $P_{17}$ has a unique valid completion, proving $\mathrm{minClues} \le 17$. $\blacksquare$

*(Formalized unconditionally with zero *`*sorry*`* in *`*UpperBounds.lean*`* via the kernel-checked reflection theorem *`*puzzle17_unique*`* and *`*minClues_le_17*`*.)*

## 3. Structural Theory and Unconditional Lower Bounds

### Theorem 3.1 (Unavoidable Sets and Exact Hitting-Set Equivalence)

For a valid grid $G$, call a subset $U \subseteq \mathcal{C}$ an **unavoidable set** of $G$ if there exists a valid grid $G' \neq G$ such that $$U = { x \in \mathcal{C} : G'(x) \neq G(x) }.$$ Let $P$ be any partial puzzle extended by $G$. Then $G$ is the unique valid solution of $P$ if and only if the clue set $C(P)$ is a **hitting set** for the family $\mathcal{U}(G)$ of all unavoidable sets of $G$, i.e., $C(P) \cap U \neq \emptyset$ for every $U \in \mathcal{U}(G)$.

**Proof.**

- ($\Rightarrow$) Suppose $G$ is the unique valid solution of $P$, and let $U = { x : G'(x) \neq G(x) } \in \mathcal{U}(G)$ for some valid $G' \neq G$. Since $G' \neq G$, $G'$ cannot extend $P$; thus there exists a clue cell $x \in C(P)$ with $G'(x) \neq P(x) = G(x)$. Then $x \in C(P) \cap U$.
- ($\Leftarrow$) Suppose $C(P)$ hits every $U \in \mathcal{U}(G)$, and let $G'$ be any valid grid extending $P$. If $G' \neq G$, then $U = { x : G'(x) \neq G(x) }$ is an unavoidable set of $G$, so there exists $x \in C(P) \cap U$. Because $x \in C(P)$ and both $G$ and $G'$ extend $P$, we have $G'(x) = P(x) = G(x)$, contradicting $x \in U$. Thus $G' = G$. $\blacksquare$

*(Formalized in *`*LowerBounds.lean*`* as *`*unique_iff_hits_unavoidable*`*.)*

### Corollary 3.2 (Disjoint Unavoidable Sets Lower Bound)

If a valid grid $G$ possesses $k$ pairwise disjoint unavoidable sets $U_1, \dots, U_k$, then every uniquely solvable subpuzzle $P$ of $G$ satisfies $|C(P)| \ge k$.

**Proof.** By Theorem 3.1, $C(P)$ contains at least one element $x_i \in U_i$ for each $i \in {1, \dots, k}$. Because the $U_i$ are pairwise disjoint, $x_1, \dots, x_k$ are $k$ distinct elements of $C(P)$, so $|C(P)| \ge k$. $\blacksquare$

*(Formalized in *`*LowerBounds.lean*`* as *`*clues_ge_card_disjoint_unavoidable*`*.)*

### Theorem 3.3 (Unconditional 8-Clue Lower Bound)

Every uniquely solvable 9×9 Sudoku puzzle must contain at least $8$ distinct digits among its clues. Consequently, $\mathrm{minClues} \ge 8$.

**Proof.** Suppose for contradiction that a uniquely solvable puzzle $P$ (with valid solution $G$) uses at most $7$ distinct digits among its clues. Since there are $9$ digits in total, at least two distinct digits $d_1 \neq d_2$ do not appear anywhere in $P$. Define $G' = \tau_{d_1, d_2} \circ G$, where $\tau_{d_1, d_2}$ is the transposition swapping $d_1$ and $d_2$ and fixing all other digits.

- Because $\tau_{d_1, d_2}$ is a bijection on $\mathcal{I}$, composing with $\tau_{d_1, d_2}$ preserves bijectivity on every row, column, and 3×3 box; hence $G'$ is a valid Sudoku grid.
- Because neither $d_1$ nor $d_2$ appears in $P$, every clue value $d$ is fixed by $\tau_{d_1, d_2}$, so $G'$ extends $P$.
- Because row $0$ of $G$ contains $d_1$ at some column $c$, we have $G'(0, c) = d_2 \neq d_1 = G(0, c)$, so $G' \neq G$.

This contradicts the uniqueness of $G$. Hence at least $8$ distinct digits appear in $P$, requiring at least $8$ clue cells, so $|C(P)| \ge 8$ and $\mathrm{minClues} \ge 8$. $\blacksquare$

*(Formalized in *`*LowerBounds.lean*`* as *`*clueDigits_card_ge_eight*`*, *`*clues_ge_eight*`*, and *`*minClues_ge_eight*`*.)*

### Theorem 3.4 (Sudoku Symmetry Group and Orbit Invariance)

Let $\Gamma$ be the group of truth-preserving Sudoku symmetries (generated by $9!$ digit relabelings, grid transpose, $3!$ band permutations, $3!$ stack permutations, $(3!)^3$ within-band row permutations, and $(3!)^3$ within-stack column permutations, of total order $2 \cdot (3!)^8 \cdot 9! = 1{,}218{,}998{,}108{,}160$). For any $g \in \Gamma$, valid grid $G$, and puzzle $P$:

1. $|C(g \cdot P)| = |C(P)|$.
1. $G$ is the unique valid solution of $P$ if and only if $g \cdot G$ is the unique valid solution of $g \cdot P$.
1. Equivalent grids $G_1 \sim G_2$ admit uniquely solvable $k$-clue subpuzzles simultaneously.

**Proof.** Every $g \in \Gamma$ acts bijectively on cells (preserving $|C(P)|$) and bijectively on valid grids with inverse $g^{-1} \in \Gamma$. If $G'$ is any valid completion of $g \cdot P$, then $g^{-1} \cdot G'$ is a valid completion of $P$, so uniqueness of $G$ forces $g^{-1} \cdot G' = G$, i.e., $G' = g \cdot G$. The converse follows by applying $g^{-1}$. $\blacksquare$

*(Formalized in *`*LowerBounds.lean*`* as *`*sym_preserves_clueCount*`*, *`*sym_preserves_unique*`*, and *`*gridEquiv_preserves_subpuzzle*`*.)*

## 4. Exact Minimality ($\mathrm{minClues} = 17$) and the McGuire–Tugemann–Civario Theorem

### Theorem 4.1 (Orbit-Reduction Theorem)

Let $R$ be a complete set of $\Gamma$-orbit representatives of all valid 9×9 Sudoku grids. If no representative $G_0 \in R$ admits a hitting set $C \subseteq \mathcal{C}$ of size $|C| \le 16$ for $\mathcal{U}(G_0)$, then no uniquely solvable 9×9 Sudoku puzzle has $\le 16$ clues, and combined with Theorem 2.1, $$\mathrm{minClues} = 17.$$

**Proof.** Suppose a puzzle $P$ with $|C(P)| \le 16$ had a unique valid solution $G$. Choose $G_0 \in R$ with $G \sim G_0$. By Theorem 3.4, $G_0$ admits a uniquely solvable subpuzzle $P'$ with $|C(P')| = |C(P)| \le 16$. By Theorem 3.1, $C(P')$ is a hitting set of size $\le 16$ for $\mathcal{U}(G_0)$, contradicting the hypothesis. Thus $\mathrm{minClues} \ge 17$, and Theorem 2.1 gives $\mathrm{minClues} \le 17$, whence $\mathrm{minClues} = 17$. $\blacksquare$

*(Formalized unconditionally in *`*Minimality.lean*`* as *`*no_le_16_of_orbit_hitting_set_bound*`* and *`*minClues_eq_17_of_orbit_hitting_set_bound*`*.)*

### Theorem 4.2 (McGuire–Tugemann–Civario, 2014 — Computational Lower Bound)

There is no uniquely solvable 16-clue 9×9 Sudoku puzzle; hence $\mathrm{minClues} = 17$.

**Overview of the Computer-Assisted Proof.** No purely human-length or elementary analytical proof of $\mathrm{minClues} \ge 17$ is known. The only known proof is the landmark computational proof by **Gary McGuire, Bastian Tugemann, and Gilles Civario** (*"There Is No 16-Clue Sudoku: Solving the Sudoku Minimum Number of Clues Problem via Hitting Set Enumeration"*, *Experimental Mathematics* 23(2):190–217, 2014; arXiv:1201.0749):

1. **Enumeration of symmetry orbits**: Felgenhauer and Jarvis (2005) showed there are $6{,}670{,}903{,}752{,}021{,}072{,}936{,}960 \approx 6.67 \times 10^{21}$ valid 9×9 Sudoku grids; Russell and Jarvis (2006) showed that quotienting by the symmetry group $\Gamma$ yields exactly $$|R| = 5{,}472{,}730{,}538$$ essentially different Sudoku grids (generated via 416 top-band equivalence classes / 44 minlex bands).
1. **Hitting-set enumeration (**`**checker**`**)**: For each representative grid $G_0 \in R$, the authors precomputed small unavoidable sets (especially size-4, size-6, and size-8 unavoidable sets) and ran a specialized dead-cell / hitting-set enumeration algorithm to test whether any 16-cell hitting set exists for $\mathcal{U}(G_0)$. Any candidate 16-clue set hitting all precomputed small unavoidable sets was tested for uniqueness using a fast Sudoku solver.
1. **Exhaustive verification**: Across all $5{,}472{,}730{,}538$ essentially different grids (requiring ~7.1 million CPU-hours on the ICHEC Stokes supercomputer), zero 16-clue uniquely solvable puzzles were found. By Theorem 4.1, no 16-clue (or smaller) Sudoku exists anywhere in the $6.67 \times 10^{21}$ grid space, establishing $\mathrm{minClues} = 17$.

### Formalization Transparency Note

Because verifying $5.47 \times 10^9$ grids (~7.1 million CPU-hours) is far beyond what can currently be replayed inside Lean 4's kernel, `Minimality.lean` keeps the formal boundary completely explicit and honest:

- **Unconditionally proved in Lean 4 (zero **`**sorry**`**, zero axioms)**:
  - `minClues_le_17` (concrete 17-clue puzzle + 64-step kernel-checked uniqueness proof),
  - `unique_iff_hits_unavoidable` and `clues_ge_card_disjoint_unavoidable`,
  - `minClues_ge_eight` ($8 \le \mathrm{minClues} \le 17$),
  - `sym_preserves_unique`, `gridEquiv_preserves_subpuzzle`, and the full orbit-reduction theorem `minClues_eq_17_of_orbit_hitting_set_bound`.
- **Isolated external computational hypothesis**:
  - `McGuireTugemannCivarioTheorem` encapsulates the exhaustive 5,472,730,538-orbit hitting-set verification, from which `no_16_clue_sudoku`, `minClues_eq_17`, and `seventeen_is_minimal` follow immediately.

## 5. Repository Index (`MathCS/MinClueSudoku/`)

| **File** | **Contents** | **Status** |
| --- | --- | --- |
| `ProblemStatement.lean` | Core definitions (`ValidGrid`, `Puzzle`, `Extends`, `UniqueSolution`, `minClues`) and canonical valid grid | Zero `sorry` |
| `UpperBounds.lean` | Verified single-elimination checker, 17-clue puzzle, 64-step certificate, `puzzle17_unique`, `minClues_le_17` | Zero `sorry` |
| `LowerBounds.lean` | Unavoidable-set hitting-set equivalence, disjoint bound, unconditional `minClues_ge_eight`, symmetry-group invariance | Zero `sorry` |
| `Minimality.lean` | Unconditional `8 ≤ minClues ≤ 17`, orbit-reduction theorem, and `minClues_eq_17` / `seventeen_is_minimal` from `McGuireTugemannCivarioTheorem` | Zero `sorry` |
| `Proofs.md` | This natural-language proof document | Complete |
