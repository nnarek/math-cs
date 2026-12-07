module

public import MathCS.MinClueSudoku.ProblemStatement
import all MathCS.MinClueSudoku.ProblemStatement
public import MathCS.MinClueSudoku.UpperBounds
public import MathCS.MinClueSudoku.LowerBounds

@[expose] public section

/-!
# Minimality of 17-Clue Sudoku (`minClues = 17`)

This file brings together the constructive upper bound (`UpperBounds.lean`) and structural
lower-bound / symmetry-reduction theory (`LowerBounds.lean`):

1. **Unconditional Bounds (`minClues_bounds`, zero `sorry`, zero axioms)**:
   `8 ≤ minClues ∧ minClues ≤ 17`.
2. **Orbit-Reduction Theorem (`minClues_eq_17_of_orbit_hitting_set_bound`, zero `sorry`, zero axioms)**:
   If `R : Set Grid` is a complete set of symmetry-orbit representatives of all valid 9×9 Sudoku
   grids (in particular, the 5,472,730,538 essentially different grids of Felgenhauer–Jarvis /
   Russell–Jarvis), and no grid `G₀ ∈ R` admits a hitting set of size `≤ 16` for its unavoidable
   sets, then:
   * no uniquely solvable 9×9 Sudoku puzzle has `≤ 16` clues, and
   * `minClues = 17`.
3. **McGuire–Tugemann–Civario (2014) Computational Certificate**:
   The only known proof that no 16-clue Sudoku exists is the landmark computer-assisted proof by
   Gary McGuire, Bastian Tugemann, and Gilles Civario (*Experimental Mathematics* 23(2):190–217,
   2014), which exhausted all 5,472,730,538 symmetry-orbit representatives in ~7.1 million
   CPU-hours via hitting-set enumeration. Rather than masking this ~7.1M-CPU-hour computation
   with a `sorry`, we state it cleanly as the explicit hypothesis `McGuireTugemannCivarioTheorem`
   and derive `minClues = 17` and `seventeen_is_minimal` formally from it.
-/

namespace MinClueSudoku

/-- **Unconditional Formal Bounds**: `8 ≤ minClues ≤ 17` (zero `sorry`, zero axioms). -/
theorem minClues_bounds : 8 ≤ minClues ∧ minClues ≤ 17 :=
  ⟨minClues_ge_eight, minClues_le_17⟩

/-- A set `R` of valid grids is a complete set of symmetry-orbit representatives. -/
def IsCompleteOrbitReps (R : Set Grid) : Prop :=
  (∀ G ∈ R, ValidGrid G) ∧ ∀ G : Grid, ValidGrid G → ∃ G₀ ∈ R, GridEquiv G G₀

/--
**Orbit-Reduction Theorem (Unconditional, zero `sorry`)**:
If `R` is a complete set of symmetry-orbit representatives and no representative `G₀ ∈ R`
has a hitting set of size `≤ 16` for its family of unavoidable sets, then no uniquely solvable
9×9 Sudoku puzzle has `≤ 16` clues.
-/
theorem no_le_16_of_orbit_hitting_set_bound {R : Set Grid}
    (hReps : IsCompleteOrbitReps R)
    (hNo16 : ∀ G₀ ∈ R, ∀ C : Finset Cell, C.card ≤ 16 → ¬ HitsAllUnavoidable G₀ C) :
    ∀ (P : Puzzle), clueCount P ≤ 16 → ¬ HasUniqueSolution P := by
  intro P hcard ⟨G, hU⟩
  rcases hReps.2 G hU.1 with ⟨G₀, hG₀R, hEquiv⟩
  rcases gridEquiv_preserves_subpuzzle hEquiv ⟨P, rfl, hU⟩ with ⟨P', hcard', hU'⟩
  have hHits : HitsAllUnavoidable G₀ (clueCells P') :=
    (unique_iff_hits_unavoidable hU'.1 hU'.2.1).mp hU'
  have hCcard : (clueCells P').card ≤ 16 := by
    change clueCount P' ≤ 16
    rw [hcard']
    exact hcard
  exact hNo16 G₀ hG₀R (clueCells P') hCcard hHits

/--
**Conditional Minimality from Orbit Hitting-Set Verification**:
Combining the orbit-reduction theorem with our unconditionally proved 17-clue Sudoku (`minClues_le_17`)
yields `minClues = 17`.
-/
theorem minClues_eq_17_of_orbit_hitting_set_bound {R : Set Grid}
    (hReps : IsCompleteOrbitReps R)
    (hNo16 : ∀ G₀ ∈ R, ∀ C : Finset Cell, C.card ≤ 16 → ¬ HitsAllUnavoidable G₀ C) :
    minClues = 17 := by
  apply le_antisymm minClues_le_17
  apply le_minClues
  intro m hm ⟨P, hcard, hU⟩
  exact no_le_16_of_orbit_hitting_set_bound hReps hNo16 P (by omega) hU

/--
**McGuire–Tugemann–Civario (2014) Computational Theorem**:
There exists a complete set `R` of symmetry-orbit representatives of all valid 9×9 Sudoku grids
(5,472,730,538 orbits) such that no representative admits a hitting set of size `≤ 16` for its
unavoidable sets.

*Reference*: G. McGuire, B. Tugemann, G. Civario,
*"There Is No 16-Clue Sudoku: Solving the Sudoku Minimum Number of Clues Problem via Hitting Set
Enumeration"*, Experimental Mathematics 23(2), 190–217 (2014), arXiv:1201.0749.
-/
def McGuireTugemannCivarioTheorem : Prop :=
  ∃ R : Set Grid, IsCompleteOrbitReps R ∧
    ∀ G₀ ∈ R, ∀ C : Finset Cell, C.card ≤ 16 → ¬ HitsAllUnavoidable G₀ C

/-- Under the McGuire–Tugemann–Civario theorem, no 9×9 Sudoku with `≤ 16` clues has a unique solution. -/
theorem no_16_clue_sudoku (hMTC : McGuireTugemannCivarioTheorem) :
    ∀ (P : Puzzle), clueCount P ≤ 16 → ¬ HasUniqueSolution P := by
  rcases hMTC with ⟨R, hReps, hNo16⟩
  exact no_le_16_of_orbit_hitting_set_bound hReps hNo16

/-- Under the McGuire–Tugemann–Civario theorem, `minClues = 17`. -/
theorem minClues_eq_17 (hMTC : McGuireTugemannCivarioTheorem) : minClues = 17 := by
  rcases hMTC with ⟨R, hReps, hNo16⟩
  exact minClues_eq_17_of_orbit_hitting_set_bound hReps hNo16

/--
**17-Clue Sudoku Minimality Theorem**:
There exists a uniquely solvable 17-clue 9×9 Sudoku puzzle (proved unconditionally in
`UpperBounds.lean`), and under `McGuireTugemannCivarioTheorem`, no uniquely solvable puzzle
exists with strictly fewer than 17 clues.
-/
theorem seventeen_is_minimal (hMTC : McGuireTugemannCivarioTheorem) :
    HasUniquePuzzleOfSize 17 ∧ ∀ k : ℕ, k < 17 → ¬ HasUniquePuzzleOfSize k := by
  refine ⟨exists_unique_17_clue, ?_⟩
  intro k hk ⟨P, hcard, hU⟩
  exact no_16_clue_sudoku hMTC P (by omega) hU

end MinClueSudoku
