module

public import MathCS.MinClueSudoku.ProblemStatement
import all MathCS.MinClueSudoku.ProblemStatement
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
# Structural Theory and Unconditional Lower Bounds for Minimum-Clue Sudoku

This file establishes the core structural theorems and unconditional lower bounds for the
9×9 Sudoku minimum-clue problem (zero `sorry`, zero axioms):

1. **Unavoidable Sets & Exact Hitting-Set Equivalence (`unique_iff_hits_unavoidable`)**:
   A partial puzzle `P` extending to a valid grid `G` has `G` as its unique solution iff
   `clueCells P` hits every unavoidable set of `G`.
2. **Disjoint Unavoidable Sets Bound (`clues_ge_card_disjoint_unavoidable`)**:
   If `G` contains `k` pairwise disjoint unavoidable sets, every uniquely solvable subpuzzle
   of `G` must have at least `k` clues.
3. **Unconditional 8-Clue Lower Bound (`clues_ge_eight`, `minClues_ge_eight`)**:
   Every uniquely solvable 9×9 Sudoku puzzle must contain at least 8 distinct digits among its
   clues (otherwise swapping two absent digits yields a second valid completion), hence `minClues ≥ 8`.
4. **Sudoku Symmetry Group Invariance (`SudokuSym`, `sym_preserves_unique`, `GridEquiv`)**:
   Truth-preserving Sudoku symmetries (digit relabelings, grid transpose, and their compositions)
   preserve validity, clue count, and uniqueness, reducing the search for `k`-clue puzzles to
   symmetry-orbit representatives of valid grids.
-/

namespace MinClueSudoku

/-! ### 1. Unavoidable Sets and Hitting-Set Characterization -/

/--
A subset `U` of cells is an **unavoidable set** of grid `G` iff `U` is the exact set of cells
where `G` differs from some other valid Sudoku grid `G' ≠ G`.
-/
def IsUnavoidableSet (G : Grid) (U : Finset Cell) : Prop :=
  ∃ G' : Grid, ValidGrid G' ∧ G' ≠ G ∧ U = Finset.univ.filter (fun rc : Cell => G' rc ≠ G rc)

/-- A clue set `C` is a hitting set for all unavoidable sets of `G`. -/
def HitsAllUnavoidable (G : Grid) (C : Finset Cell) : Prop :=
  ∀ U : Finset Cell, IsUnavoidableSet G U → (C ∩ U).Nonempty

/--
**Hitting-Set Equivalence Theorem**:
For any valid grid `G` extending puzzle `P`, `G` is the unique solution of `P` if and only if
`clueCells P` hits every unavoidable set of `G`.
-/
theorem unique_iff_hits_unavoidable {P : Puzzle} {G : Grid}
    (hG : ValidGrid G) (hExt : Extends P G) :
    UniqueSolution P G ↔ HitsAllUnavoidable G (clueCells P) := by
  constructor
  · rintro ⟨_, _, hUniq⟩ U ⟨G', hG', hne, rfl⟩
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hExt' : Extends P G' := by
      intro rc d hP
      have hmemC : rc ∈ clueCells P := by
        simp [clueCells, hP]
      have hnotU : rc ∉ Finset.univ.filter (fun x : Cell => G' x ≠ G x) := by
        intro hmemU
        have hmem : rc ∈ clueCells P ∩ Finset.univ.filter (fun x : Cell => G' x ≠ G x) :=
          Finset.mem_inter.mpr ⟨hmemC, hmemU⟩
        rw [hEmpty] at hmem
        exact Finset.notMem_empty rc hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotU
      rw [hnotU]
      exact hExt rc d hP
    exact hne (hUniq G' hG' hExt')
  · intro hHits
    refine ⟨hG, hExt, ?_⟩
    intro G' hG' hExt'
    by_contra hne
    let U : Finset Cell := Finset.univ.filter (fun rc : Cell => G' rc ≠ G rc)
    have hUnav : IsUnavoidableSet G U := ⟨G', hG', hne, rfl⟩
    rcases hHits U hUnav with ⟨rc, hrc⟩
    rw [Finset.mem_inter] at hrc
    rcases hrc with ⟨hmemC, hmemU⟩
    simp only [clueCells, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hmemC
    rcases hmemC with ⟨d, hd⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hmemU
    exact hmemU (by rw [hExt' rc d hd, hExt rc d hd])

/--
**Disjoint Unavoidable Sets Lower Bound**:
If `F` is a family of pairwise disjoint unavoidable sets of `G` and `UniqueSolution P G`,
then `clueCount P ≥ F.card`.
-/
theorem clues_ge_card_disjoint_unavoidable {P : Puzzle} {G : Grid}
    (hU : UniqueSolution P G) (F : Finset (Finset Cell))
    (hUnav : ∀ U ∈ F, IsUnavoidableSet G U)
    (hDisj : (F : Set (Finset Cell)).PairwiseDisjoint id) :
    F.card ≤ clueCount P := by
  classical
  have hHits : HitsAllUnavoidable G (clueCells P) :=
    (unique_iff_hits_unavoidable hU.1 hU.2.1).mp hU
  have hWit : ∀ U : Finset Cell, U ∈ F → ∃ rc : Cell, rc ∈ clueCells P ∩ U :=
    fun U hUF => hHits U (hUnav U hUF)
  let pick : Finset Cell → Cell := fun U =>
    if h : U ∈ F then (hWit U h).choose else (0, 0)
  have hpick_mem : ∀ U ∈ F, pick U ∈ clueCells P ∧ pick U ∈ U := by
    intro U hUF
    simp only [pick, dif_pos hUF]
    exact Finset.mem_inter.mp (hWit U hUF).choose_spec
  have hInj : Set.InjOn pick (F : Set (Finset Cell)) := by
    intro U₁ hU₁ U₂ hU₂ heq
    by_contra hne
    have hdisj12 : Disjoint U₁ U₂ := hDisj hU₁ hU₂ hne
    have hm1 : pick U₁ ∈ U₁ := (hpick_mem U₁ hU₁).2
    have hm2 : pick U₁ ∈ U₂ := by rw [heq]; exact (hpick_mem U₂ hU₂).2
    exact Finset.disjoint_left.mp hdisj12 hm1 hm2
  have hMap : ∀ U ∈ F, pick U ∈ clueCells P := fun U hUF => (hpick_mem U hUF).1
  exact Finset.card_le_card_of_injOn pick hMap hInj

/-! ### 2. Unconditional 8-Clue Lower Bound (Digit-Swap Argument) -/

/-- The set of distinct digits that appear as clues in puzzle `P`. -/
def clueDigits (P : Puzzle) : Finset Digit :=
  Finset.univ.filter (fun d : Digit => ∃ rc : Cell, P rc = some d)

/-- Permuting digits preserves Sudoku grid validity. -/
lemma validGrid_comp_perm {G : Grid} (hG : ValidGrid G) (σ : Equiv.Perm Digit) :
    ValidGrid (fun rc => σ (G rc)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    exact σ.bijective.comp (hG.row_bijective r)
  · intro c
    exact σ.bijective.comp (hG.col_bijective c)
  · intro br bc
    exact σ.bijective.comp (hG.box_bijective br bc)

/-- Swapping two distinct digits in a valid grid always produces a strictly different grid. -/
lemma swap_digits_ne {G : Grid} (hG : ValidGrid G) {d₁ d₂ : Digit} (hne : d₁ ≠ d₂) :
    (fun rc : Cell => Equiv.swap d₁ d₂ (G rc)) ≠ G := by
  intro heq
  rcases hG.row_surj 0 d₁ with ⟨c, hc⟩
  have hval := congr_fun heq (0, c)
  simp only [hc, Equiv.swap_apply_left] at hval
  exact hne hval.symm

/-- Every uniquely solvable 9×9 Sudoku must contain at least 8 distinct digits among its clues. -/
theorem clueDigits_card_ge_eight {P : Puzzle} {G : Grid} (hU : UniqueSolution P G) :
    8 ≤ (clueDigits P).card := by
  by_contra hlt
  push_neg at hlt
  have hComplCard : 1 < (Finset.univ \ clueDigits P).card := by
    have hsub : clueDigits P ⊆ (Finset.univ : Finset Digit) := Finset.subset_univ _
    have hcard : (Finset.univ \ clueDigits P).card =
        (Finset.univ : Finset Digit).card - (clueDigits P).card :=
      Finset.card_sdiff_of_subset hsub
    have huniv : (Finset.univ : Finset Digit).card = 9 := by decide
    omega
  rw [Finset.one_lt_card] at hComplCard
  rcases hComplCard with ⟨d₁, hd₁, d₂, hd₂, hne⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, clueDigits,
    Finset.mem_filter, not_exists] at hd₁ hd₂
  let G' : Grid := fun rc => Equiv.swap d₁ d₂ (G rc)
  have hG' : ValidGrid G' := validGrid_comp_perm hU.1 (Equiv.swap d₁ d₂)
  have hExt' : Extends P G' := by
    intro rc d hP
    have hd_ne1 : d ≠ d₁ := by
      intro h; subst h; exact hd₁ rc hP
    have hd_ne2 : d ≠ d₂ := by
      intro h; subst h; exact hd₂ rc hP
    simp only [G', hU.2.1 rc d hP]
    exact Equiv.swap_apply_of_ne_of_ne hd_ne1 hd_ne2
  have hEq : G' = G := hU.2.2 G' hG' hExt'
  exact swap_digits_ne hU.1 hne hEq

/-- Every uniquely solvable 9×9 Sudoku puzzle has at least 8 clues. -/
theorem clues_ge_eight {P : Puzzle} {G : Grid} (hU : UniqueSolution P G) :
    8 ≤ clueCount P := by
  classical
  have h8 : 8 ≤ (clueDigits P).card := clueDigits_card_ge_eight hU
  have hWit : ∀ d : Digit, d ∈ clueDigits P → ∃ rc : Cell, P rc = some d := by
    intro d hd
    simp only [clueDigits, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact hd
  let pickCell : Digit → Cell := fun d =>
    if h : d ∈ clueDigits P then (hWit d h).choose else (0, 0)
  have hInj : Set.InjOn pickCell (clueDigits P : Set Digit) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 : P (pickCell d₁) = some d₁ := by
      simp only [pickCell, dif_pos (Finset.mem_coe.mp hd₁)]; exact (hWit d₁ hd₁).choose_spec
    have h2 : P (pickCell d₂) = some d₂ := by
      simp only [pickCell, dif_pos (Finset.mem_coe.mp hd₂)]; exact (hWit d₂ hd₂).choose_spec
    rw [heq] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  have hMap : ∀ d ∈ clueDigits P, pickCell d ∈ clueCells P := by
    intro d hd
    have h1 : P (pickCell d) = some d := by
      simp only [pickCell, dif_pos hd]; exact (hWit d hd).choose_spec
    simp [clueCells, h1]
  exact le_trans h8 (Finset.card_le_card_of_injOn pickCell hMap hInj)

/-- **Unconditional Lower Bound**: `8 ≤ minClues`. -/
theorem minClues_ge_eight : 8 ≤ minClues := by
  rcases minClues_spec with ⟨P, hcard, G, hU⟩
  rw [← hcard]
  exact clues_ge_eight hU

/-! ### 3. Sudoku Symmetry Group & Orbit Invariance -/

/--
A truth-preserving symmetry of 9×9 Sudoku consists of a digit permutation and a cell permutation
such that both the forward and inverse actions preserve `ValidGrid`.
-/
structure SudokuSym where
  digitPerm : Equiv.Perm Digit
  cellPerm : Equiv.Perm Cell
  preserves_valid : ∀ G : Grid, ValidGrid G → ValidGrid (fun rc => digitPerm (G (cellPerm.symm rc)))
  preserves_valid_inv : ∀ G : Grid, ValidGrid G → ValidGrid (fun rc => digitPerm.symm (G (cellPerm rc)))

/-- Action of a Sudoku symmetry on a completed grid. -/
def applySymGrid (g : SudokuSym) (G : Grid) : Grid :=
  fun rc => g.digitPerm (G (g.cellPerm.symm rc))

/-- Action of a Sudoku symmetry on a partial puzzle. -/
def applySymPuzzle (g : SudokuSym) (P : Puzzle) : Puzzle :=
  fun rc => (P (g.cellPerm.symm rc)).map g.digitPerm

/-- Identity Sudoku symmetry. -/
def SudokuSym.id : SudokuSym where
  digitPerm := Equiv.refl Digit
  cellPerm := Equiv.refl Cell
  preserves_valid := fun _ hG => hG
  preserves_valid_inv := fun _ hG => hG

/-- Inverse of a Sudoku symmetry. -/
def SudokuSym.symm (g : SudokuSym) : SudokuSym where
  digitPerm := g.digitPerm.symm
  cellPerm := g.cellPerm.symm
  preserves_valid := g.preserves_valid_inv
  preserves_valid_inv := g.preserves_valid

/-- Composition of two Sudoku symmetries. -/
def SudokuSym.comp (g₂ g₁ : SudokuSym) : SudokuSym where
  digitPerm := g₁.digitPerm.trans g₂.digitPerm
  cellPerm := g₁.cellPerm.trans g₂.cellPerm
  preserves_valid := fun G hG => g₂.preserves_valid _ (g₁.preserves_valid G hG)
  preserves_valid_inv := fun G hG => g₁.preserves_valid_inv _ (g₂.preserves_valid_inv G hG)

/-- Digit-relabeling symmetry (`S₉`). -/
def SudokuSym.ofDigitPerm (σ : Equiv.Perm Digit) : SudokuSym where
  digitPerm := σ
  cellPerm := Equiv.refl Cell
  preserves_valid := fun _ hG => validGrid_comp_perm hG σ
  preserves_valid_inv := fun _ hG => validGrid_comp_perm hG σ.symm

/-- Grid transpose symmetry `(r, c) ↦ (c, r)`. -/
def SudokuSym.transpose : SudokuSym where
  digitPerm := Equiv.refl Digit
  cellPerm := Equiv.prodComm Coord Coord
  preserves_valid := fun G hG => by
    refine ⟨?_, ?_, ?_⟩
    · intro r; exact hG.col_bijective r
    · intro c; exact hG.row_bijective c
    · intro br bc
      exact (hG.box_bijective bc br).comp (Equiv.prodComm (Fin 3) (Fin 3)).bijective
  preserves_valid_inv := fun G hG => by
    refine ⟨?_, ?_, ?_⟩
    · intro r; exact hG.col_bijective r
    · intro c; exact hG.row_bijective c
    · intro br bc
      exact (hG.box_bijective bc br).comp (Equiv.prodComm (Fin 3) (Fin 3)).bijective

private lemma applySymGrid_symm_left (g : SudokuSym) (G : Grid) :
    applySymGrid g.symm (applySymGrid g G) = G := by
  funext rc
  simp [applySymGrid, SudokuSym.symm]

private lemma applySymGrid_symm_right (g : SudokuSym) (G : Grid) :
    applySymGrid g (applySymGrid g.symm G) = G := by
  funext rc
  simp [applySymGrid, SudokuSym.symm]

private lemma applySymPuzzle_symm_left (g : SudokuSym) (P : Puzzle) :
    applySymPuzzle g.symm (applySymPuzzle g P) = P := by
  funext rc
  simp [applySymPuzzle, SudokuSym.symm, Option.map_map]

/-- Sudoku symmetries preserve the number of clues. -/
theorem sym_preserves_clueCount (g : SudokuSym) (P : Puzzle) :
    clueCount (applySymPuzzle g P) = clueCount P := by
  unfold clueCount clueCells
  refine Finset.card_bij (fun rc _ => g.cellPerm.symm rc) ?_ ?_ ?_
  · intro rc hrc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, applySymPuzzle,
      Option.isSome_map] at hrc ⊢
    exact hrc
  · intro rc₁ _ rc₂ _ h
    exact g.cellPerm.symm.injective h
  · intro rc hrc
    refine ⟨g.cellPerm rc, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, applySymPuzzle,
      Option.isSome_map, Equiv.symm_apply_apply] at hrc ⊢
    exact hrc

/-- Sudoku symmetries preserve puzzle extension. -/
theorem sym_preserves_extends (g : SudokuSym) (P : Puzzle) (G : Grid) :
    Extends P G ↔ Extends (applySymPuzzle g P) (applySymGrid g G) := by
  constructor
  · intro hExt rc d hP
    unfold applySymPuzzle at hP
    cases hd₀ : P (g.cellPerm.symm rc) with
    | none => simp [hd₀] at hP
    | some d₀ =>
      simp only [hd₀, Option.map_some, Option.some.injEq] at hP
      subst hP
      simp only [applySymGrid]
      rw [hExt (g.cellPerm.symm rc) d₀ hd₀]
  · intro hExt rc d hP
    have h := hExt (g.cellPerm rc) (g.digitPerm d) (by simp [applySymPuzzle, hP])
    simp only [applySymGrid, Equiv.symm_apply_apply] at h
    exact g.digitPerm.injective h

/-- Sudoku symmetries preserve uniqueness of solution. -/
theorem sym_preserves_unique (g : SudokuSym) (P : Puzzle) (G : Grid) :
    UniqueSolution P G ↔ UniqueSolution (applySymPuzzle g P) (applySymGrid g G) := by
  constructor
  · rintro ⟨hG, hExt, hUniq⟩
    refine ⟨g.preserves_valid G hG, (sym_preserves_extends g P G).mp hExt, ?_⟩
    intro G' hG' hExt'
    let G₀ : Grid := applySymGrid g.symm G'
    have hG₀ : ValidGrid G₀ := g.preserves_valid_inv G' hG'
    have hExt₀ : Extends P G₀ := by
      have h1 : applySymGrid g G₀ = G' := applySymGrid_symm_right g G'
      rw [← h1] at hExt'
      exact (sym_preserves_extends g P G₀).mpr hExt'
    have hEq : G₀ = G := hUniq G₀ hG₀ hExt₀
    rw [← applySymGrid_symm_right g G']
    exact congrArg (applySymGrid g) hEq
  · rintro ⟨hG, hExt, hUniq⟩
    refine ⟨?_, (sym_preserves_extends g P G).mpr hExt, ?_⟩
    · have h := g.preserves_valid_inv _ hG
      rw [← applySymGrid_symm_left g G]
      exact h
    · intro G' hG' hExt'
      have hEq : applySymGrid g G' = applySymGrid g G :=
        hUniq _ (g.preserves_valid G' hG') ((sym_preserves_extends g P G').mp hExt')
      have hEq' := congr_arg (applySymGrid g.symm) hEq
      simpa [applySymGrid_symm_left] using hEq'

/-- Two valid Sudoku grids are equivalent iff one is obtained from the other by a `SudokuSym`. -/
def GridEquiv (G₁ G₂ : Grid) : Prop :=
  ∃ g : SudokuSym, applySymGrid g G₁ = G₂

lemma GridEquiv.refl (G : Grid) : GridEquiv G G :=
  ⟨SudokuSym.id, rfl⟩

lemma GridEquiv.symm {G₁ G₂ : Grid} (h : GridEquiv G₁ G₂) : GridEquiv G₂ G₁ := by
  rcases h with ⟨g, rfl⟩
  exact ⟨g.symm, applySymGrid_symm_left g G₁⟩

lemma GridEquiv.trans {G₁ G₂ G₃ : Grid} (h₁ : GridEquiv G₁ G₂) (h₂ : GridEquiv G₂ G₃) :
    GridEquiv G₁ G₃ := by
  rcases h₁ with ⟨g₁, rfl⟩
  rcases h₂ with ⟨g₂, rfl⟩
  exact ⟨SudokuSym.comp g₂ g₁, rfl⟩

/-- Equivalent grids admit uniquely solvable `k`-clue subpuzzles simultaneously. -/
theorem gridEquiv_preserves_subpuzzle {G₁ G₂ : Grid} {k : ℕ} (heq : GridEquiv G₁ G₂) :
    (∃ P : Puzzle, clueCount P = k ∧ UniqueSolution P G₁) →
    (∃ P' : Puzzle, clueCount P' = k ∧ UniqueSolution P' G₂) := by
  rintro ⟨P, hcard, hU⟩
  rcases heq with ⟨g, rfl⟩
  refine ⟨applySymPuzzle g P, ?_, (sym_preserves_unique g P G₁).mp hU⟩
  rw [sym_preserves_clueCount, hcard]

end MinClueSudoku
