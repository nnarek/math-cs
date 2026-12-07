module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

@[expose] public section

/-!
# Finding a Random Particle on the Integer Line: Problem Statement

This file formalizes the **1D Discrete Linear Search Problem** (finding a hidden particle with
known finite discrete distribution on `ℤ`):

## Setting & Rules
* A particle is hidden at an unknown integer cell `X ∈ [a, b] ⊂ ℤ`, where `bounds = (a, b) : ℤ × ℤ`
  with `a ≤ b`.
* The particle's location follows a known discrete probability distribution `D : DiscreteDist (a, b)`
  with rational probabilities `prob : ℤ → ℚ` supported on `Finset.Icc a b` summing to `1`.
* A searcher starts at position `0` at time `0`. The searcher can only observe the cell it currently
  occupies; to inspect another cell, it must walk to it by unit steps (`-1` or `+1`), each step
  taking `1` unit of time.
* The search ends at the first time `hitTime w X` when the searcher enters cell `X` (in particular,
  `hitTime w 0 = 0`).
* Objective: find a covering search walk `w` (and, equivalently, a zigzag turning-point sequence
  `pts : List ℤ`) minimizing the expected discovery time `expectedTime D w = ∑ x ∈ [a, b], p(x) · T_w(x)`.

## Main Definitions
* `DiscreteDist bounds` — finite discrete probability distribution on `[bounds.1, bounds.2]`.
* `leftBound bounds`, `rightBound bounds` — effective search interval `[min a 0, max b 0]` containing `0`.
* `Step`, `positions`, `Covers`, `CoversOutside` — unit-step walks on `ℤ` and coverage predicates.
* `firstHitAux`, `hitTime`, `expectedTime` — first-visit time and expected discovery time.
* `remProb`, `remExpectedTime` — remaining unsearched probability mass and conditional-free tail cost.
* `segmentSteps`, `walkFromWaypoints` — zigzag walk reconstructed from a list of turning points / waypoints.
* `IsOptimalWalk`, `IsOptimalWaypoints` — exact global optimality over all covering walks on `ℤ`.
-/

open scoped BigOperators

namespace FindingRandomParticle

/-- A discrete probability distribution on `ℤ` supported within `[bounds.1, bounds.2]`. -/
structure DiscreteDist (bounds : ℤ × ℤ) where
  prob : ℤ → ℚ
  h_le : bounds.1 ≤ bounds.2
  nonneg : ∀ x : ℤ, 0 ≤ prob x
  support : ∀ x : ℤ, x < bounds.1 ∨ bounds.2 < x → prob x = 0
  sum_one : ∑ x ∈ Finset.Icc bounds.1 bounds.2, prob x = 1

/-- Left boundary of the effective search interval `[min a 0, max b 0]` containing the origin `0`. -/
def leftBound (bounds : ℤ × ℤ) : ℤ := min bounds.1 0

/-- Right boundary of the effective search interval `[min a 0, max b 0]` containing the origin `0`. -/
def rightBound (bounds : ℤ × ℤ) : ℤ := max bounds.2 0

private lemma leftBound_le_zero (bounds : ℤ × ℤ) : leftBound bounds ≤ 0 :=
  min_le_right bounds.1 0

private lemma zero_le_rightBound (bounds : ℤ × ℤ) : 0 ≤ rightBound bounds :=
  le_max_right bounds.2 0

private lemma leftBound_le_fst (bounds : ℤ × ℤ) : leftBound bounds ≤ bounds.1 :=
  min_le_left bounds.1 0

private lemma snd_le_rightBound (bounds : ℤ × ℤ) : bounds.2 ≤ rightBound bounds :=
  le_max_left bounds.2 0

private lemma leftBound_le_rightBound (bounds : ℤ × ℤ) : leftBound bounds ≤ rightBound bounds :=
  le_trans (leftBound_le_zero bounds) (zero_le_rightBound bounds)

/-- A single unit step on `ℤ`: `left` (`-1`) or `right` (`+1`). -/
inductive Step : Type
  | left
  | right
  deriving DecidableEq, Repr

/-- Signed displacement of a step (`left ↦ -1`, `right ↦ +1`). -/
def Step.toInt : Step → ℤ
  | .left => -1
  | .right => 1

/-- Reverse a step direction. -/
def Step.flip : Step → Step
  | .left => .right
  | .right => .left

/-- Sequence of integer positions visited by walk `w` starting from `start`. -/
def positions (start : ℤ) : List Step → List ℤ
  | [] => [start]
  | s :: ss => start :: positions (start + s.toInt) ss

/-- Final position reached after executing walk `w` from `start`. -/
def endPos (start : ℤ) : List Step → ℤ
  | [] => start
  | s :: ss => endPos (start + s.toInt) ss

private lemma mem_positions_self (start : ℤ) (w : List Step) : start ∈ positions start w := by
  cases w with
  | nil => simp [positions]
  | cons s ss => simp [positions]

private lemma positions_append (start : ℤ) (w₁ w₂ : List Step) :
    positions start (w₁ ++ w₂) = (positions start w₁).dropLast ++ positions (endPos start w₁) w₂ := by
  induction w₁ generalizing start with
  | nil => simp [positions, endPos]
  | cons s ss ih =>
    simp only [List.cons_append, positions, endPos]
    have hne : positions (start + s.toInt) ss ≠ [] := by
      cases ss <;> simp [positions]
    rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ih]

/-- A walk `w` starting at `0` covers `[bounds.1, bounds.2]` iff every cell in `[a, b]` is visited. -/
def Covers (bounds : ℤ × ℤ) (w : List Step) : Prop :=
  ∀ x : ℤ, bounds.1 ≤ x → x ≤ bounds.2 → x ∈ positions 0 w

/-- Generalized coverage predicate: walk `w` starting from `pos` visits every cell in `[a, b] \ [l, r]`. -/
def CoversOutside (bounds : ℤ × ℤ) (l r pos : ℤ) (w : List Step) : Prop :=
  ∀ x : ℤ, bounds.1 ≤ x → x ≤ bounds.2 → (x < l ∨ r < x) → x ∈ positions pos w

private lemma coversOutside_zero_of_covers {bounds : ℤ × ℤ} {w : List Step} (h : Covers bounds w) :
    CoversOutside bounds 0 0 0 w := by
  intro x h1 h2 _
  exact h x h1 h2

private lemma covers_of_coversOutside_zero {bounds : ℤ × ℤ} {w : List Step}
    (h : CoversOutside bounds 0 0 0 w) : Covers bounds w := by
  intro x h1 h2
  by_cases hx : x = 0
  · subst hx; exact mem_positions_self 0 w
  · exact h x h1 h2 (by omega)

/-- First hitting time (0-indexed position in a list of visited cells). -/
def firstHitAux (x : ℤ) : List ℤ → ℕ
  | [] => 0
  | p :: ps => if p = x then 0 else 1 + firstHitAux x ps

/-- First time step at which walk `w` (starting from `0`) visits cell `x`. -/
def hitTime (w : List Step) (x : ℤ) : ℕ :=
  firstHitAux x (positions 0 w)

private lemma hitTime_zero (w : List Step) : hitTime w 0 = 0 := by
  unfold hitTime
  cases w <;> simp [positions, firstHitAux]

private lemma firstHitAux_append_of_not_mem (x : ℤ) (l₁ l₂ : List ℤ) (h : x ∉ l₁) :
    firstHitAux x (l₁ ++ l₂) = l₁.length + firstHitAux x l₂ := by
  induction l₁ with
  | nil => simp
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at h
    have hne : p ≠ x := Ne.symm h.1
    simp only [List.cons_append, firstHitAux, hne, ↓reduceIte, List.length_cons]
    rw [ih h.2]
    omega

/-- Unsearched cells of `[bounds.1, bounds.2]` lying strictly outside `[l, r]`. -/
def unsearched (bounds : ℤ × ℤ) (l r : ℤ) : Finset ℤ :=
  (Finset.Icc bounds.1 bounds.2).filter (fun x => x < l ∨ r < x)

/-- Total remaining probability mass strictly outside the explored interval `[l, r]`. -/
def remProb {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (l r : ℤ) : ℚ :=
  ∑ x ∈ unsearched bounds l r, D.prob x

private lemma remProb_nonneg {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (l r : ℤ) :
    0 ≤ remProb D l r :=
  Finset.sum_nonneg (fun x _ => D.nonneg x)

private lemma unsearched_eq_empty_of_covered {bounds : ℤ × ℤ} {l r : ℤ}
    (hl : l ≤ leftBound bounds) (hr : rightBound bounds ≤ r) :
    unsearched bounds l r = ∅ := by
  ext x
  simp only [unsearched, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
    not_and, not_or, not_lt]
  intro ⟨h1, h2⟩
  have ha : leftBound bounds ≤ bounds.1 := leftBound_le_fst bounds
  have hb : bounds.2 ≤ rightBound bounds := snd_le_rightBound bounds
  omega

private lemma remProb_eq_zero_of_covered {bounds : ℤ × ℤ} (D : DiscreteDist bounds) {l r : ℤ}
    (hl : l ≤ leftBound bounds) (hr : rightBound bounds ≤ r) :
    remProb D l r = 0 := by
  simp [remProb, unsearched_eq_empty_of_covered hl hr]

/-- Expected discovery time of walk `w` starting at `0` under distribution `D`. -/
def expectedTime {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (w : List Step) : ℚ :=
  ∑ x ∈ Finset.Icc bounds.1 bounds.2, D.prob x * (hitTime w x : ℚ)

/-- Remaining expected discovery time for unsearched cells outside `[l, r]` starting from `pos`. -/
def remExpectedTime {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (l r pos : ℤ) (w : List Step) : ℚ :=
  ∑ x ∈ unsearched bounds l r, D.prob x * (firstHitAux x (positions pos w) : ℚ)

private lemma expectedTime_eq_remExpectedTime_zero {bounds : ℤ × ℤ} (D : DiscreteDist bounds)
    (w : List Step) : expectedTime D w = remExpectedTime D 0 0 0 w := by
  unfold expectedTime remExpectedTime unsearched
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc bounds.1 bounds.2)
    (fun x : ℤ => x < 0 ∨ 0 < x)]
  have hzero :
      ∑ x ∈ (Finset.Icc bounds.1 bounds.2).filter (fun x : ℤ => ¬(x < 0 ∨ 0 < x)),
        D.prob x * (hitTime w x : ℚ) = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    simp only [Finset.mem_filter] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [hitTime_zero]
  rw [hzero, add_zero]
  rfl

/-! ### Straight Segments and Zigzag Turning-Point Plans -/

/-- Direct walk of `|target - cur|` unit steps moving straight from `cur` to `target`. -/
def segmentSteps (cur target : ℤ) : List Step :=
  if cur ≤ target then
    List.replicate (target - cur).toNat Step.right
  else
    List.replicate (cur - target).toNat Step.left

private lemma endPos_replicate_right (start : ℤ) (n : ℕ) :
    endPos start (List.replicate n Step.right) = start + (n : ℤ) := by
  induction n generalizing start with
  | zero => simp [endPos]
  | succ k ih =>
    simp only [List.replicate_succ, endPos, Step.toInt]
    rw [ih]
    push_cast
    ring

private lemma endPos_replicate_left (start : ℤ) (n : ℕ) :
    endPos start (List.replicate n Step.left) = start - (n : ℤ) := by
  induction n generalizing start with
  | zero => simp [endPos]
  | succ k ih =>
    simp only [List.replicate_succ, endPos, Step.toInt]
    rw [ih]
    push_cast
    ring

private lemma endPos_segmentSteps (cur target : ℤ) :
    endPos cur (segmentSteps cur target) = target := by
  unfold segmentSteps
  split_ifs with h
  · rw [endPos_replicate_right]
    omega
  · rw [endPos_replicate_left]
    omega

lemma segmentSteps_append_right {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) :
    segmentSteps a b ++ segmentSteps b c = segmentSteps a c := by
  have h3 : a ≤ c := le_trans h1 h2
  simp only [segmentSteps, h1, h2, h3, ↓reduceIte, ← List.replicate_add]
  congr 1
  omega

lemma segmentSteps_append_left {a b c : ℤ} (h1 : b < a) (h2 : c < b) :
    segmentSteps a b ++ segmentSteps b c = segmentSteps a c := by
  have h1' : ¬(a ≤ b) := by omega
  have h2' : ¬(b ≤ c) := by omega
  have h3' : ¬(a ≤ c) := by omega
  simp only [segmentSteps, h1', h2', h3', ↓reduceIte, ← List.replicate_add]
  congr 1
  omega

/-- Convert a list of waypoints `[t₁, t₂, ..., tₖ]` starting from `cur` into a unit-step walk. -/
def walkFromWaypointsAux (cur : ℤ) : List ℤ → List Step
  | [] => []
  | t :: ts => segmentSteps cur t ++ walkFromWaypointsAux t ts

/-- Convert a list of zigzag waypoints `[t₁, t₂, ..., tₖ]` starting from `0` into a unit-step walk. -/
def walkFromWaypoints (pts : List ℤ) : List Step :=
  walkFromWaypointsAux 0 pts

/-- A covering walk `w` is globally optimal iff no covering walk has strictly smaller expected time. -/
def IsOptimalWalk {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (w : List Step) : Prop :=
  Covers bounds w ∧ ∀ w' : List Step, Covers bounds w' → expectedTime D w ≤ expectedTime D w'

/-- A waypoint list `pts` is globally optimal iff its reconstructed zigzag walk is globally optimal. -/
def IsOptimalWaypoints {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (pts : List ℤ) : Prop :=
  IsOptimalWalk D (walkFromWaypoints pts)

end FindingRandomParticle
