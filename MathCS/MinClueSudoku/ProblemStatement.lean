module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic

@[expose] public section

/-!
# Minimum Clue 9×9 Sudoku Problem: Problem Statement

This file formalizes the classic 9×9 Sudoku Minimum Number of Clues Problem:
what is the smallest integer `k` such that there exists a 9×9 Sudoku puzzle with `k` given
clues having a **unique** valid completion?

## Main Definitions
* `Coord`, `Digit` — `Fin 9` (0-indexed rows, columns, and digits `0..8` representing `1..9`).
* `Cell` — `Coord × Coord`.
* `Grid` — a complete 9×9 assignment `Cell → Digit`.
* `Puzzle` — a partial 9×9 assignment `Cell → Option Digit`.
* `ValidGrid G` — every row, column, and 3×3 box of `G` is a bijection onto `Digit`.
* `Extends P G` — `G` agrees with `P` on every given clue.
* `clueCells P`, `clueCount P` — the set and cardinality of given clues in `P`.
* `UniqueSolution P G`, `HasUniqueSolution P` — `G` is the unique valid completion of `P`.
* `HasUniquePuzzleOfSize k` — existence of a uniquely solvable puzzle with exactly `k` clues.
* `minClues` — the minimum number of clues of any uniquely solvable 9×9 Sudoku puzzle.
-/

namespace MinClueSudoku

/-- Row or column coordinate in a 9×9 Sudoku grid (`0..8`). -/
abbrev Coord := Fin 9

/-- Sudoku digit (`0..8` representing human digits `1..9`). -/
abbrev Digit := Fin 9

/-- A cell `(row, col)` in the 9×9 Sudoku grid. -/
abbrev Cell := Coord × Coord

/-- A completed 9×9 Sudoku grid. -/
abbrev Grid := Cell → Digit

/-- A partial 9×9 Sudoku puzzle (`none` = empty cell, `some d` = clue `d`). -/
abbrev Puzzle := Cell → Option Digit

/-- The 3×3 box coordinates `(r / 3, c / 3)` of cell `(r, c)`. -/
def boxIndex (r c : Coord) : Fin 3 × Fin 3 :=
  (⟨r.val / 3, by omega⟩, ⟨c.val / 3, by omega⟩)

/-- Two cells lie in the same 3×3 box. -/
def sameBox (u v : Cell) : Prop :=
  boxIndex u.1 u.2 = boxIndex v.1 v.2

instance : DecidableRel sameBox := fun u v =>
  inferInstanceAs (Decidable (boxIndex u.1 u.2 = boxIndex v.1 v.2))

/-- Cell at local offset `p : Fin 3 × Fin 3` inside 3×3 box `(br, bc)`. -/
def boxCell (br bc : Fin 3) (p : Fin 3 × Fin 3) : Cell :=
  (⟨br.val * 3 + p.1.val, by omega⟩, ⟨bc.val * 3 + p.2.val, by omega⟩)

/-- Two cells share a Sudoku house (same row, same column, or same 3×3 box). -/
def samePeer (u v : Cell) : Prop :=
  u.1 = v.1 ∨ u.2 = v.2 ∨ sameBox u v

instance : DecidableRel samePeer := fun u v =>
  inferInstanceAs (Decidable (u.1 = v.1 ∨ u.2 = v.2 ∨ sameBox u v))

/-- A completed 9×9 grid is valid iff every row, column, and 3×3 box contains each digit once. -/
structure ValidGrid (G : Grid) : Prop where
  row_bijective : ∀ r : Coord, Function.Bijective (fun c : Coord => G (r, c))
  col_bijective : ∀ c : Coord, Function.Bijective (fun r : Coord => G (r, c))
  box_bijective : ∀ br bc : Fin 3, Function.Bijective (fun p : Fin 3 × Fin 3 => G (boxCell br bc p))

private lemma ValidGrid.row_inj {G : Grid} (hG : ValidGrid G) {r c₁ c₂ : Coord}
    (h : G (r, c₁) = G (r, c₂)) : c₁ = c₂ :=
  (hG.row_bijective r).1 h

private lemma ValidGrid.col_inj {G : Grid} (hG : ValidGrid G) {r₁ r₂ c : Coord}
    (h : G (r₁, c) = G (r₂, c)) : r₁ = r₂ :=
  (hG.col_bijective c).1 h

private lemma ValidGrid.box_inj {G : Grid} (hG : ValidGrid G) {br bc : Fin 3} {p₁ p₂ : Fin 3 × Fin 3}
    (h : G (boxCell br bc p₁) = G (boxCell br bc p₂)) : p₁ = p₂ :=
  (hG.box_bijective br bc).1 h

private lemma ValidGrid.row_surj {G : Grid} (hG : ValidGrid G) (r : Coord) (v : Digit) :
    ∃ c : Coord, G (r, c) = v :=
  (hG.row_bijective r).2 v

private lemma ValidGrid.col_surj {G : Grid} (hG : ValidGrid G) (c : Coord) (v : Digit) :
    ∃ r : Coord, G (r, c) = v :=
  (hG.col_bijective c).2 v

private lemma ValidGrid.box_surj {G : Grid} (hG : ValidGrid G) (br bc : Fin 3) (v : Digit) :
    ∃ p : Fin 3 × Fin 3, G (boxCell br bc p) = v :=
  (hG.box_bijective br bc).2 v

/-- Distinct cells in the same row, column, or 3×3 box must hold distinct digits in a valid grid. -/
lemma ValidGrid.ne_of_samePeer {G : Grid} (hG : ValidGrid G) {u v : Cell}
    (hne : u ≠ v) (hpeer : samePeer u v) : G u ≠ G v := by
  intro heq
  rcases hpeer with hr | hc | hb
  · have hvu : v = (u.1, v.2) := Prod.ext hr.symm rfl
    have hc' : u.2 = v.2 := hG.row_inj (r := u.1) (by rw [Prod.mk.eta, ← hvu]; exact heq)
    exact hne (Prod.ext hr hc')
  · have hvu : v = (v.1, u.2) := Prod.ext rfl hc.symm
    have hr' : u.1 = v.1 := hG.col_inj (c := u.2) (by rw [Prod.mk.eta, ← hvu]; exact heq)
    exact hne (Prod.ext hr' hc)
  · simp only [sameBox, boxIndex, Prod.mk.injEq, Fin.mk.injEq] at hb
    rcases hb with ⟨hbr, hbc⟩
    let br : Fin 3 := ⟨u.1.val / 3, by omega⟩
    let bc : Fin 3 := ⟨u.2.val / 3, by omega⟩
    let p₁ : Fin 3 × Fin 3 := (⟨u.1.val % 3, by omega⟩, ⟨u.2.val % 3, by omega⟩)
    let p₂ : Fin 3 × Fin 3 := (⟨v.1.val % 3, by omega⟩, ⟨v.2.val % 3, by omega⟩)
    have hu : boxCell br bc p₁ = u := by
      ext <;> simp [boxCell, br, bc, p₁] <;> omega
    have hv : boxCell br bc p₂ = v := by
      ext <;> simp [boxCell, br, bc, p₂, hbr, hbc] <;> omega
    have hp : p₁ = p₂ := hG.box_inj (by rw [hu, hv]; exact heq)
    apply hne
    rw [← hu, ← hv, hp]

/-- Grid `G` extends puzzle `P` iff `G` agrees with `P` on every filled clue cell. -/
def Extends (P : Puzzle) (G : Grid) : Prop :=
  ∀ (rc : Cell) (d : Digit), P rc = some d → G rc = d

/-- The finite set of cells containing a given clue in puzzle `P`. -/
def clueCells (P : Puzzle) : Finset Cell :=
  Finset.univ.filter (fun rc : Cell => (P rc).isSome)

/-- The number of given clues in puzzle `P`. -/
def clueCount (P : Puzzle) : ℕ :=
  (clueCells P).card

/-- `G` is the unique valid Sudoku completion of puzzle `P`. -/
def UniqueSolution (P : Puzzle) (G : Grid) : Prop :=
  ValidGrid G ∧ Extends P G ∧ ∀ G' : Grid, ValidGrid G' → Extends P G' → G' = G

/-- Puzzle `P` admits a unique valid Sudoku solution. -/
def HasUniqueSolution (P : Puzzle) : Prop :=
  ∃ G : Grid, UniqueSolution P G

/-- There exists a uniquely solvable 9×9 Sudoku puzzle with exactly `k` clues. -/
def HasUniquePuzzleOfSize (k : ℕ) : Prop :=
  ∃ P : Puzzle, clueCount P = k ∧ HasUniqueSolution P

/-- The canonical band-shifted valid 9×9 Sudoku grid `G(r, c) = (3*r + r/3 + c) mod 9`. -/
def standardGrid : Grid := fun rc =>
  ⟨(3 * rc.1.val + rc.1.val / 3 + rc.2.val) % 9, Nat.mod_lt _ (by omega)⟩

lemma standardGrid_valid : ValidGrid standardGrid := by
  -- Column and box injectivity of `standardGrid` are finite facts; `omega` is too weak here.
  have hcol : ∀ c r₁ r₂ : Coord, standardGrid (r₁, c) = standardGrid (r₂, c) → r₁ = r₂ := by
    decide
  have hbox : ∀ (br bc : Fin 3) (p₁ p₂ : Fin 3 × Fin 3),
      standardGrid (boxCell br bc p₁) = standardGrid (boxCell br bc p₂) → p₁ = p₂ := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro r
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ h
      simp only [standardGrid, Fin.mk.injEq] at h
      ext; omega
    · intro v
      refine ⟨⟨(v.val + 9 - (3 * r.val + r.val / 3) % 9) % 9, Nat.mod_lt _ (by omega)⟩, ?_⟩
      ext; simp only [standardGrid]; omega
  · intro c
    refine ⟨?_, ?_⟩
    · intro r₁ r₂ h
      exact hcol c r₁ r₂ h
    · intro v
      have hfin : Function.Injective (fun r : Coord => standardGrid (r, c)) :=
        fun r₁ r₂ h => hcol c r₁ r₂ h
      exact (Finite.injective_iff_surjective.mp hfin) v
  · intro br bc
    have hfin : Function.Injective (fun p : Fin 3 × Fin 3 => standardGrid (boxCell br bc p)) :=
      fun p₁ p₂ h => hbox br bc p₁ p₂ h
    exact ⟨hfin, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfin, by decide⟩ |>.2⟩

/-- Every valid grid gives a trivial 81-clue uniquely solvable puzzle. -/
def fullPuzzle (G : Grid) : Puzzle := fun rc => some (G rc)

lemma fullPuzzle_clueCount (G : Grid) : clueCount (fullPuzzle G) = 81 := by
  simp only [clueCount, clueCells, fullPuzzle, Option.isSome_some, Finset.filter_true]
  decide

lemma fullPuzzle_unique {G : Grid} (hG : ValidGrid G) : UniqueSolution (fullPuzzle G) G := by
  refine ⟨hG, ?_, ?_⟩
  · intro rc d h
    simp only [fullPuzzle, Option.some.injEq] at h
    exact h
  · intro G' _ hExt
    funext rc
    exact hExt rc (G rc) rfl

theorem exists_unique_puzzle : ∃ k : ℕ, HasUniquePuzzleOfSize k :=
  ⟨81, fullPuzzle standardGrid, fullPuzzle_clueCount standardGrid,
    ⟨standardGrid, fullPuzzle_unique standardGrid_valid⟩⟩

/-- The minimum number of clues in any uniquely solvable 9×9 Sudoku puzzle. -/
noncomputable def minClues : ℕ := by
  classical
  exact Nat.find exists_unique_puzzle

private theorem minClues_spec : HasUniquePuzzleOfSize minClues := by
  classical
  exact Nat.find_spec exists_unique_puzzle

private theorem minClues_le {k : ℕ} (hk : HasUniquePuzzleOfSize k) : minClues ≤ k := by
  classical
  exact Nat.find_min' exists_unique_puzzle hk

private theorem le_minClues {k : ℕ} (h : ∀ m : ℕ, m < k → ¬ HasUniquePuzzleOfSize m) : k ≤ minClues := by
  by_contra hlt
  push_neg at hlt
  exact h minClues hlt minClues_spec

end MinClueSudoku
