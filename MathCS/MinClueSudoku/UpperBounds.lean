module

public import MathCS.MinClueSudoku.ProblemStatement
import all MathCS.MinClueSudoku.ProblemStatement

@[expose] public section

/-!
# Upper Bound (`minClues ≤ 17`) via a Formally Verified 17-Clue Sudoku

This file proves unconditionally (zero `sorry`, zero axioms) that `minClues ≤ 17` by exhibiting
a concrete 17-clue 9×9 Sudoku puzzle from Gordon Royle's catalog:

```
. . . | . . . | . 1 .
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

We build a formally verified deductive certificate checker (`DeductiveStep`, `validStep`,
`checkSteps_sound`) supporting naked singles and hidden singles (row, column, and 3×3 box),
and certify all 64 deductions from `puzzle17` to `solution17` directly inside Lean's kernel.
-/

namespace MinClueSudoku

/-- Flat 81-entry board representation for fast kernel reduction. -/
abbrev Board := List (Option Digit)

/-- Convert a flat 81-entry `Board` to a `Puzzle`. -/
def boardToPuzzle (b : Board) : Puzzle :=
  fun rc => (b[rc.1.val * 9 + rc.2.val]?).join

/-- Update cell `(r, c)` of `b` to `some v`. -/
def boardSet (b : Board) (r c : Coord) (v : Digit) : Board :=
  b.set (r.val * 9 + c.val) (some v)

private lemma boardSet_length (b : Board) (r c : Coord) (v : Digit) :
    (boardSet b r c v).length = b.length :=
  List.length_set

private lemma cell_idx_lt (r c : Coord) : r.val * 9 + c.val < 81 := by
  omega

private lemma cell_idx_inj {r₁ c₁ r₂ c₂ : Coord}
    (h : r₁.val * 9 + c₁.val = r₂.val * 9 + c₂.val) : (r₁, c₁) = (r₂, c₂) := by
  ext <;> dsimp only <;> omega

private lemma boardToPuzzle_set {b : Board} (hlen : b.length = 81) (r c : Coord) (v : Digit) (rc : Cell) :
    boardToPuzzle (boardSet b r c v) rc =
      if rc = (r, c) then some v else boardToPuzzle b rc := by
  unfold boardToPuzzle boardSet
  have hlt : r.val * 9 + c.val < b.length := by rw [hlen]; exact cell_idx_lt r c
  by_cases heq : rc = (r, c)
  · subst heq
    simp [List.getElem?_set_self hlt]
  · have hne : r.val * 9 + c.val ≠ rc.1.val * 9 + rc.2.val := by
      intro h
      exact heq (cell_idx_inj h.symm)
    simp [heq, List.getElem?_set_ne hne]

/-! ### Verified Single-Elimination Checker -/

/-- True iff digit `v` appears in row `r` at some column `c' ≠ c`. -/
def seenInRowOther (b : Board) (r c : Coord) (v : Digit) : Bool :=
  (List.finRange 9).any (fun c' => (c' != c) && (boardToPuzzle b (r, c') == some v))

/-- True iff digit `v` appears in column `c` at some row `r' ≠ r`. -/
def seenInColOther (b : Board) (r c : Coord) (v : Digit) : Bool :=
  (List.finRange 9).any (fun r' => (r' != r) && (boardToPuzzle b (r', c) == some v))

/-- True iff digit `v` appears in the 3×3 box of `(r, c)` at some cell `(r', c') ≠ (r, c)`. -/
def seenInBoxOther (b : Board) (r c : Coord) (v : Digit) : Bool :=
  (List.finRange 3).any (fun dr =>
    (List.finRange 3).any (fun dc =>
      let r' : Coord := ⟨(r.val / 3) * 3 + dr.val, by omega⟩
      let c' : Coord := ⟨(c.val / 3) * 3 + dc.val, by omega⟩
      ((r', c') != (r, c)) && (boardToPuzzle b (r', c') == some v)))

/-- True iff some peer of `(r, c)` already contains digit `v` on board `b`. -/
def peerSees (b : Board) (r c : Coord) (v : Digit) : Bool :=
  seenInRowOther b r c v || seenInColOther b r c v || seenInBoxOther b r c v

private lemma ne_of_peerSees {b : Board} {G : Grid} {r c : Coord} {v : Digit}
    (hG : ValidGrid G) (hExt : Extends (boardToPuzzle b) G)
    (hSeen : peerSees b r c v = true) : G (r, c) ≠ v := by
  simp only [peerSees, Bool.or_eq_true] at hSeen
  rcases hSeen with (hRow | hCol) | hBox
  · simp only [seenInRowOther, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hRow
    rcases hRow with ⟨c', _, hne, hval⟩
    have hG' : G (r, c') = v := hExt (r, c') v hval
    intro heq
    exact hne (hG.row_inj (by rw [hG', heq]))
  · simp only [seenInColOther, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hCol
    rcases hCol with ⟨r', _, hne, hval⟩
    have hG' : G (r', c) = v := hExt (r', c) v hval
    intro heq
    exact hne (hG.col_inj (by rw [hG', heq]))
  · simp only [seenInBoxOther, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hBox
    rcases hBox with ⟨dr, _, dc, _, hne, hval⟩
    let r' : Coord := ⟨(r.val / 3) * 3 + dr.val, by omega⟩
    let c' : Coord := ⟨(c.val / 3) * 3 + dc.val, by omega⟩
    have hG' : G (r', c') = v := hExt (r', c') v hval
    have hpeer : samePeer (r', c') (r, c) := by
      right; right
      simp only [sameBox, boxIndex, r', c', Prod.mk.injEq, Fin.mk.injEq]
      constructor <;> omega
    intro heq
    exact hG.ne_of_samePeer hne hpeer (by rw [hG', heq])

/-- True iff cell `(r, c)` cannot hold digit `v` (either filled with another digit or seen by a peer). -/
def ruledOut (b : Board) (r c : Coord) (v : Digit) : Bool :=
  match boardToPuzzle b (r, c) with
  | some u => u != v
  | none => peerSees b r c v

private lemma ne_of_ruledOut {b : Board} {G : Grid} {r c : Coord} {v : Digit}
    (hG : ValidGrid G) (hExt : Extends (boardToPuzzle b) G)
    (hOut : ruledOut b r c v = true) : G (r, c) ≠ v := by
  unfold ruledOut at hOut
  cases hcell : boardToPuzzle b (r, c) with
  | none =>
    rw [hcell] at hOut
    exact ne_of_peerSees hG hExt hOut
  | some u =>
    rw [hcell] at hOut
    simp only [bne_iff_ne] at hOut
    rw [hExt (r, c) u hcell]
    exact hOut

/-- A single logical deduction step forcing cell `(r, c)` to equal `v`. -/
inductive DeductiveStep where
  | naked (r c v : Coord)
  | hiddenRow (r c v : Coord)
  | hiddenCol (r c v : Coord)
  | hiddenBox (r c v : Coord)
  deriving DecidableEq, Repr

/-- Decidable check that a single deduction step is logically forced by `b`. -/
def validStep (b : Board) : DeductiveStep → Bool
  | .naked r c v =>
    (List.finRange 9).all (fun u => (u == v) || peerSees b r c u)
  | .hiddenRow r c v =>
    (List.finRange 9).all (fun c' => (c' == c) || ruledOut b r c' v)
  | .hiddenCol r c v =>
    (List.finRange 9).all (fun r' => (r' == r) || ruledOut b r' c v)
  | .hiddenBox r c v =>
    (List.finRange 3).all (fun dr =>
      (List.finRange 3).all (fun dc =>
        let r' : Coord := ⟨(r.val / 3) * 3 + dr.val, by omega⟩
        let c' : Coord := ⟨(c.val / 3) * 3 + dc.val, by omega⟩
        ((r', c') == (r, c)) || ruledOut b r' c' v))

/-- Apply a deduction step to `b`. -/
def applyStep (b : Board) : DeductiveStep → Board
  | .naked r c v => boardSet b r c v
  | .hiddenRow r c v => boardSet b r c v
  | .hiddenCol r c v => boardSet b r c v
  | .hiddenBox r c v => boardSet b r c v

private lemma applyStep_length (b : Board) (s : DeductiveStep) :
    (applyStep b s).length = b.length := by
  cases s <;> exact boardSet_length _ _ _ _

private lemma validStep_forces {b : Board} {s : DeductiveStep} {G : Grid}
    (hG : ValidGrid G) (hExt : Extends (boardToPuzzle b) G)
    (hOk : validStep b s = true) :
    match s with
    | .naked r c v | .hiddenRow r c v | .hiddenCol r c v | .hiddenBox r c v => G (r, c) = v := by
  cases s with
  | naked r c v =>
    simp only [validStep, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hOk
    have hu := hOk (G (r, c)) (List.mem_finRange _)
    rcases hu with heq | hseen
    · exact heq
    · exact False.elim (ne_of_peerSees hG hExt hseen rfl)
  | hiddenRow r c v =>
    simp only [validStep, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hOk
    rcases hG.row_surj r v with ⟨c', hc'⟩
    have h := hOk c' (List.mem_finRange _)
    rcases h with rfl | hout
    · exact hc'
    · exact False.elim (ne_of_ruledOut hG hExt hout hc')
  | hiddenCol r c v =>
    simp only [validStep, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hOk
    rcases hG.col_surj c v with ⟨r', hr'⟩
    have h := hOk r' (List.mem_finRange _)
    rcases h with rfl | hout
    · exact hr'
    · exact False.elim (ne_of_ruledOut hG hExt hout hr')
  | hiddenBox r c v =>
    simp only [validStep, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hOk
    let br : Fin 3 := ⟨r.val / 3, by omega⟩
    let bc : Fin 3 := ⟨c.val / 3, by omega⟩
    rcases hG.box_surj br bc v with ⟨⟨dr, dc⟩, hp⟩
    have h := hOk dr (List.mem_finRange _) dc (List.mem_finRange _)
    rcases h with heq | hout
    · have hcell : boxCell br bc (dr, dc) = (r, c) := heq
      show G (r, c) = v
      rw [← hcell]
      exact hp
    · exact False.elim (ne_of_ruledOut hG hExt hout hp)

private lemma validStep_sound {b : Board} {s : DeductiveStep} {G : Grid}
    (hlen : b.length = 81) (hG : ValidGrid G) (hExt : Extends (boardToPuzzle b) G)
    (hOk : validStep b s = true) :
    Extends (boardToPuzzle (applyStep b s)) G := by
  have hForce := validStep_forces hG hExt hOk
  cases s with
  | naked r c v | hiddenRow r c v | hiddenCol r c v | hiddenBox r c v =>
    intro rc d hrc
    rw [applyStep, boardToPuzzle_set hlen] at hrc
    split_ifs at hrc with heq
    · subst heq
      simp only [Option.some.injEq] at hrc
      rw [← hrc]
      exact hForce
    · exact hExt rc d hrc

/-- Verify a sequence of deduction steps starting from `b`. -/
def checkSteps : Board → List DeductiveStep → Bool
  | _, [] => true
  | b, s :: rest => validStep b s && checkSteps (applyStep b s) rest

/-- Run a sequence of deduction steps starting from `b`. -/
def runSteps : Board → List DeductiveStep → Board
  | b, [] => b
  | b, s :: rest => runSteps (applyStep b s) rest

private lemma checkSteps_sound {b : Board} {steps : List DeductiveStep} {G : Grid}
    (hlen : b.length = 81) (hG : ValidGrid G) (hExt : Extends (boardToPuzzle b) G)
    (hOk : checkSteps b steps = true) :
    Extends (boardToPuzzle (runSteps b steps)) G := by
  induction steps generalizing b with
  | nil => exact hExt
  | cons s rest ih =>
    simp only [checkSteps, Bool.and_eq_true] at hOk
    have hExt' := validStep_sound hlen hG hExt hOk.1
    have hlen' : (applyStep b s).length = 81 := by rw [applyStep_length, hlen]
    exact ih hlen' hExt' hOk.2

/-! ### Explicit 17-Clue Sudoku Puzzle, Solution, and 64-Step Certificate -/

/-- A 17-clue Sudoku puzzle (0-indexed digits `0..8` representing `1..9`). -/
def puzzle17Board : Board :=
[
  none, none, none, none, none, none, none, some 0, none,
  some 3, none, none, none, none, none, none, none, none,
  none, some 1, none, none, none, none, none, none, none,
  none, none, none, none, some 4, none, some 3, none, some 6,
  none, none, some 7, none, none, none, some 2, none, none,
  none, none, some 0, none, some 8, none, none, none, none,
  some 2, none, none, some 3, none, none, some 1, none, none,
  none, some 4, none, some 0, none, none, none, none, none,
  none, none, none, some 7, none, some 5, none, none, none
]

/-- The 17-clue Sudoku puzzle as a `Puzzle`. -/
def puzzle17 : Puzzle := boardToPuzzle puzzle17Board

/-- The unique completed solution grid (0-indexed digits `0..8`). -/
def solution17List : List Digit :=
[
  5, 8, 2, 6, 7, 3, 4, 0, 1,
  3, 7, 6, 4, 0, 1, 8, 2, 5,
  0, 1, 4, 8, 5, 2, 7, 6, 3,
  8, 2, 1, 5, 4, 0, 3, 7, 6,
  4, 5, 7, 1, 3, 6, 2, 8, 0,
  6, 3, 0, 2, 8, 7, 5, 1, 4,
  2, 0, 8, 3, 6, 4, 1, 5, 7,
  7, 4, 5, 0, 1, 8, 6, 3, 2,
  1, 6, 3, 7, 2, 5, 0, 4, 8
]

/-- The unique completed solution as a `Grid`. -/
def solution17 : Grid := fun rc =>
  solution17List.getD (rc.1.val * 9 + rc.2.val) 0

/-- Verified 64-step singles-only deduction certificate from `puzzle17` to `solution17`. -/
def proofSteps17 : List DeductiveStep :=
[
  .naked 6 4 6,
  .hiddenRow 3 5 0,
  .hiddenRow 3 7 7,
  .hiddenRow 4 8 0,
  .hiddenRow 5 5 7,
  .hiddenRow 5 1 3,
  .hiddenRow 5 3 2,
  .hiddenRow 5 0 6,
  .hiddenRow 6 1 0,
  .hiddenRow 1 4 0,
  .hiddenRow 2 0 0,
  .hiddenRow 6 8 7,
  .hiddenRow 7 0 7,
  .hiddenRow 8 6 0,
  .hiddenBox 4 0 4,
  .hiddenBox 4 7 8,
  .naked 4 1 5,
  .hiddenRow 3 3 5,
  .hiddenCol 0 0 5,
  .hiddenCol 2 4 5,
  .hiddenRow 2 6 7,
  .hiddenRow 1 1 7,
  .hiddenRow 0 4 7,
  .hiddenCol 4 4 3,
  .hiddenBox 6 5 4,
  .naked 6 7 5,
  .naked 6 2 8,
  .naked 8 0 1,
  .naked 3 0 8,
  .naked 3 1 2,
  .naked 3 2 1,
  .naked 8 1 6,
  .naked 0 1 8,
  .naked 8 2 3,
  .naked 7 2 5,
  .naked 8 4 2,
  .naked 7 4 1,
  .naked 7 5 8,
  .naked 7 6 6,
  .naked 0 6 4,
  .naked 5 6 5,
  .naked 1 6 8,
  .naked 8 7 4,
  .naked 5 7 1,
  .naked 5 8 4,
  .naked 8 8 8,
  .hiddenRow 1 8 5,
  .hiddenRow 2 3 8,
  .hiddenRow 2 2 4,
  .hiddenRow 1 3 4,
  .hiddenRow 1 5 1,
  .naked 0 3 6,
  .naked 0 2 2,
  .naked 0 5 3,
  .naked 0 8 1,
  .naked 1 2 6,
  .naked 1 7 2,
  .naked 2 5 2,
  .naked 2 8 3,
  .naked 2 7 6,
  .naked 4 3 1,
  .naked 4 5 6,
  .naked 7 7 3,
  .naked 7 8 2
]

private theorem puzzle17Board_length : puzzle17Board.length = 81 := by decide

private theorem puzzle17_clueCount : clueCount puzzle17 = 17 := by decide

private lemma solution17_row_inj : ∀ r : Coord, Function.Injective (fun c : Coord => solution17 (r, c)) := by
  decide

private lemma solution17_col_inj : ∀ c : Coord, Function.Injective (fun r : Coord => solution17 (r, c)) := by
  decide

private lemma solution17_box_inj :
    ∀ (br bc : Fin 3), Function.Injective (fun p : Fin 3 × Fin 3 => solution17 (boxCell br bc p)) := by
  decide

private theorem solution17_valid : ValidGrid solution17 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    exact ⟨solution17_row_inj r, Finite.injective_iff_surjective.mp (solution17_row_inj r)⟩
  · intro c
    exact ⟨solution17_col_inj c, Finite.injective_iff_surjective.mp (solution17_col_inj c)⟩
  · intro br bc
    exact ⟨solution17_box_inj br bc,
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨solution17_box_inj br bc, by decide⟩ |>.2⟩

private theorem puzzle17_extends : Extends puzzle17 solution17 := by
  unfold Extends
  decide

private theorem proofSteps17_valid : checkSteps puzzle17Board proofSteps17 = true := by
  decide

private theorem proofSteps17_complete :
    ∀ rc : Cell, boardToPuzzle (runSteps puzzle17Board proofSteps17) rc = some (solution17 rc) := by
  decide

/-- **Uniqueness of `puzzle17`**: `solution17` is the unique valid completion of `puzzle17`. -/
theorem puzzle17_unique : UniqueSolution puzzle17 solution17 := by
  refine ⟨solution17_valid, puzzle17_extends, ?_⟩
  intro G hG hExt
  have hEnd : Extends (boardToPuzzle (runSteps puzzle17Board proofSteps17)) G :=
    checkSteps_sound puzzle17Board_length hG hExt proofSteps17_valid
  funext rc
  exact hEnd rc (solution17 rc) (proofSteps17_complete rc)

theorem exists_unique_17_clue : HasUniquePuzzleOfSize 17 :=
  ⟨puzzle17, puzzle17_clueCount, ⟨solution17, puzzle17_unique⟩⟩

/-- **Exact Upper Bound**: `minClues ≤ 17` (unconditional, zero `sorry`, zero axioms). -/
theorem minClues_le_17 : minClues ≤ 17 :=
  minClues_le exists_unique_17_clue

end MinClueSudoku
