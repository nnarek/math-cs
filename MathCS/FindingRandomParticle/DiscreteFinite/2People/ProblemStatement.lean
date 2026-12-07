module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

@[expose] public section

/-!
# Finding a Random Particle on `ℤ` with Two Searchers (Find-and-Return-to-0): Problem Statement

This file formalizes the **2-Person Face-to-Face Find-and-Return-to-0 Search Problem** on `ℤ`:

## Setting & Rules
* A particle is hidden at an unknown integer cell `X ∈ [a, b] ⊂ ℤ` according to a known finite
  discrete probability distribution `D : DiscreteDist (a, b)` over `ℚ`.
* Two searchers (Agent 1 and Agent 2) start at position `0` at time `t = 0`.
* They may agree on a joint strategy beforehand, but **cannot communicate** when in different
  cells and **cannot leave marks/hints** in cells.
* At each discrete step `t → t + 1`, each agent chooses an action in `{-1, 0, +1}` (move left,
  stay, or move right).
* Until an agent either discovers `X` itself or meets the other agent (who already knows `X` was
  found) in the same cell, it has no new information and follows its pre-agreed **nominal
  trajectory** `w₁` or `w₂` (ending at `0` and staying at `0`).
* Once Agent `i` discovers `X` at time `t₀ = firstHit wᵢ X`, it can intercept the other agent at
  any time `t ≥ t₀` where `|posAt w_other t - X| ≤ t - t₀`; both then walk straight back to `0`,
  finishing at time `t + |posAt w_other t|`.
* **Goal**: minimize the expected time until the particle has been found and **both** agents have
  returned to cell `0`.

## Main Definitions & Structural Theorems (Zero `sorry`, Zero Axioms)
* `DiscreteDist bounds`, `leftBound`, `rightBound` — finite discrete distribution and search bounds.
* `Action`, `Traj`, `posAt`, `firstHit` — nominal trajectories with moves in `{-1, 0, +1}`.
* `interceptTime`, `completionTime`, `expectedReturnTime` — exact face-to-face completion time.
* `posAt_abs_le_time` — speed limit `|posAt w t| ≤ t`.
* `completionTime_ge_two_abs`, `expectedReturnTime_ge_two_E_abs` — universal speed-of-light /
  wireless-communication lower bound `E[T] ≥ 2 · E[|X|]`.
* `slack`, `retTime`, `slack_mono`, `retTime_mono` — exact `(s, r)`-plane monotonicity.
* `opposite_side_intercept_iff` — exact equivalence `|y - x| ≤ t - t₀ ↔ slack w t ≥ t₀ + |x|`
  whenever `x` and `y` lie on opposite sides of `0`.
-/

open scoped BigOperators

namespace FindingRandomParticle.TwoPeople

/-- A discrete probability distribution on `ℤ` supported within `[bounds.1, bounds.2]`. -/
structure DiscreteDist (bounds : ℤ × ℤ) where
  prob : ℤ → ℚ
  h_le : bounds.1 ≤ bounds.2
  nonneg : ∀ x : ℤ, 0 ≤ prob x
  support : ∀ x : ℤ, x < bounds.1 ∨ bounds.2 < x → prob x = 0
  sum_one : ∑ x ∈ Finset.Icc bounds.1 bounds.2, prob x = 1

/-- Left boundary of the effective search interval `[min a 0, max b 0]` containing `0`. -/
def leftBound (bounds : ℤ × ℤ) : ℤ := min bounds.1 0

/-- Right boundary of the effective search interval `[min a 0, max b 0]` containing `0`. -/
def rightBound (bounds : ℤ × ℤ) : ℤ := max bounds.2 0

private lemma leftBound_le_zero (bounds : ℤ × ℤ) : leftBound bounds ≤ 0 := min_le_right bounds.1 0
private lemma zero_le_rightBound (bounds : ℤ × ℤ) : 0 ≤ rightBound bounds := le_max_right bounds.2 0
private lemma leftBound_le_fst (bounds : ℤ × ℤ) : leftBound bounds ≤ bounds.1 := min_le_left bounds.1 0
private lemma snd_le_rightBound (bounds : ℤ × ℤ) : bounds.2 ≤ rightBound bounds := le_max_left bounds.2 0

/-- A single-step action of an agent on `ℤ`: move left (`-1`), stay (`0`), or move right (`+1`). -/
inductive Action : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Signed displacement of an action in `{-1, 0, +1}`. -/
def Action.toInt : Action → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

private lemma Action.abs_toInt_le_one (a : Action) : |a.toInt| ≤ 1 := by
  cases a <;> decide

/-- A finite nominal (uninformed) trajectory starting at `0` (after finishing, the agent stays). -/
abbrev Traj := List Action

/-- Position of an agent starting at `start` after `t` steps of trajectory `w`. -/
def posAtAux (start : ℤ) : Traj → ℕ → ℤ
  | _, 0 => start
  | [], _ + 1 => start
  | a :: as, t + 1 => posAtAux (start + a.toInt) as t

/-- Position of an agent starting at `0` at time `t`. -/
def posAt (w : Traj) (t : ℕ) : ℤ := posAtAux 0 w t

/-- A nominal trajectory is valid if it finishes back at the origin `0`. -/
def ValidTraj (w : Traj) : Prop := posAt w w.length = 0

private lemma posAtAux_step_bound (start : ℤ) (w : Traj) (t : ℕ) :
    |posAtAux start w (t + 1) - posAtAux start w t| ≤ 1 := by
  induction w generalizing start t with
  | nil =>
    cases t <;> simp [posAtAux]
  | cons a as ih =>
    cases t with
    | zero =>
      simp only [posAtAux]
      have hsub : start + a.toInt - start = a.toInt := by ring
      rw [hsub]
      exact a.abs_toInt_le_one
    | succ t' =>
      simpa [posAtAux] using ih (start + a.toInt) t'

/-- Single-step speed limit: `|posAt w (t + 1) - posAt w t| ≤ 1`. -/
lemma posAt_step_bound (w : Traj) (t : ℕ) :
    |posAt w (t + 1) - posAt w t| ≤ 1 :=
  posAtAux_step_bound 0 w t

/-- Global speed limit: `|posAt w t| ≤ t` for all `t : ℕ`. -/
lemma posAt_abs_le_time (w : Traj) (t : ℕ) : |posAt w t| ≤ (t : ℤ) := by
  induction t with
  | zero => simp [posAt, posAtAux]
  | succ k ih =>
    have hstep := posAt_step_bound w k
    have htri : |posAt w (k + 1)| ≤ |posAt w (k + 1) - posAt w k| + |posAt w k| := by
      have := abs_add_le (posAt w (k + 1) - posAt w k) (posAt w k)
      simpa [sub_add_cancel] using this
    push_cast
    linarith

private lemma posAtAux_past_length (start : ℤ) (w : Traj) (t : ℕ) (ht : w.length ≤ t) :
    posAtAux start w t = posAtAux start w w.length := by
  induction w generalizing start t with
  | nil =>
    cases t <;> simp [posAtAux]
  | cons a as ih =>
    cases t with
    | zero => simp at ht
    | succ t' =>
      simp only [List.length_cons] at ht ⊢
      simp only [posAtAux]
      exact ih (start + a.toInt) t' (by omega)

private lemma posAt_eq_zero_past_length {w : Traj} (hv : ValidTraj w) {t : ℕ} (ht : w.length ≤ t) :
    posAt w t = 0 := by
  unfold posAt
  rw [posAtAux_past_length 0 w t ht]
  exact hv

/-! ### Exact `(s, r)`-Plane Coordinates & Monotonicity -/

/-- Slack coordinate `s(t) = t - |posAt w t|` (cumulative return/wait progress). -/
def slack (w : Traj) (t : ℕ) : ℤ := (t : ℤ) - |posAt w t|

/-- Return-time coordinate `r(t) = t + |posAt w t|` (time to reach `0` if informed at `t`). -/
def retTime (w : Traj) (t : ℕ) : ℤ := (t : ℤ) + |posAt w t|

/-- `slack w t` is monotonically non-decreasing in `t`. -/
theorem slack_mono (w : Traj) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : slack w t₁ ≤ slack w t₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ih ?_
    unfold slack
    have hstep := posAt_step_bound w m
    have htri : |posAt w (m + 1)| ≤ |posAt w m| + 1 := by
      have := abs_add_le (posAt w (m + 1) - posAt w m) (posAt w m)
      rw [sub_add_cancel] at this
      linarith
    push_cast
    linarith

/-- `retTime w t` is monotonically non-decreasing in `t`. -/
theorem retTime_mono (w : Traj) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : retTime w t₁ ≤ retTime w t₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ih ?_
    unfold retTime
    have hstep := posAt_step_bound w m
    have htri : |posAt w m| ≤ |posAt w (m + 1)| + 1 := by
      have := abs_add_le (posAt w m - posAt w (m + 1)) (posAt w (m + 1))
      rw [sub_add_cancel, abs_sub_comm] at this
      linarith
    push_cast
    linarith

/--
**Opposite-Side Interception Criterion**:
When the discovered particle `x` and the other agent's position `posAt w t` lie on opposite sides
of the origin `0` (i.e. `x * posAt w t ≤ 0`), the finder starting at `(x, t₀)` can intercept the
other agent at time `t ≥ t₀` if and only if `slack w t ≥ t₀ + |x|`.
-/
theorem opposite_side_intercept_iff (w : Traj) (x : ℤ) (t₀ t : ℕ)
    (hopp : (0 ≤ x ∧ posAt w t ≤ 0) ∨ (x ≤ 0 ∧ 0 ≤ posAt w t)) :
    |posAt w t - x| ≤ (t : ℤ) - (t₀ : ℤ) ↔ (t₀ : ℤ) + |x| ≤ slack w t := by
  unfold slack
  rcases hopp with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h1 : |x| = x := abs_of_nonneg hx
    have h2 : |posAt w t| = -posAt w t := abs_of_nonpos hy
    have h3 : |posAt w t - x| = x - posAt w t := by
      rw [abs_of_nonpos (by omega)]; ring
    rw [h1, h2, h3]
    omega
  · have h1 : |x| = -x := abs_of_nonpos hx
    have h2 : |posAt w t| = posAt w t := abs_of_nonneg hy
    have h3 : |posAt w t - x| = posAt w t - x := abs_of_nonneg (by omega)
    rw [h1, h2, h3]
    omega

/-! ### First Discovery, Face-to-Face Interception, and Expected Return Time -/

/-- First time `t ≤ w.length` at which trajectory `w` visits `x`, or `none` if never visited. -/
def firstHitOpt (w : Traj) (x : ℤ) : Option ℕ :=
  (List.range (w.length + 1)).find? (fun t => decide (posAt w t = x))

/-- A pair of trajectories `(w₁, w₂)` covers `[bounds.1, bounds.2]` iff every cell is visited. -/
def CoversPair (bounds : ℤ × ℤ) (w₁ w₂ : Traj) : Prop :=
  ∀ x : ℤ, bounds.1 ≤ x → x ≤ bounds.2 →
    (firstHitOpt w₁ x).isSome ∨ (firstHitOpt w₂ x).isSome

/--
Minimum face-to-face completion time when one agent discovers `x` at time `t₀` and intercepts
the other agent (following nominal trajectory `wOther`, which ends at `0`).
We search `t ∈ [t₀, max wOther.length (t₀ + |x|.toNat)]`, where `t_end` is guaranteed feasible
whenever `ValidTraj wOther`.
-/
def interceptTime (wOther : Traj) (x : ℤ) (t₀ : ℕ) : ℕ :=
  let tMax := max wOther.length (t₀ + |x|.toNat)
  let candidates := (List.range (tMax + 1)).filter (fun t =>
    decide (t₀ ≤ t ∧ |posAt wOther t - x| ≤ (t : ℤ) - (t₀ : ℤ)))
  candidates.foldl (fun acc t => min acc (t + |posAt wOther t|.toNat)) (tMax + |posAt wOther tMax|.toNat)

private lemma interceptTime_ge_two_abs (wOther : Traj) (x : ℤ) (t₀ : ℕ) (ht₀ : |x|.toNat ≤ t₀) :
    2 * |x|.toNat ≤ interceptTime wOther x t₀ := by
  unfold interceptTime
  set tMax := max wOther.length (t₀ + |x|.toNat)
  have hinit : 2 * |x|.toNat ≤ tMax + |posAt wOther tMax|.toNat := by omega
  have hstep : ∀ (acc : ℕ) (l : List ℕ),
      2 * |x|.toNat ≤ acc →
      (∀ t ∈ l, t₀ ≤ t ∧ |posAt wOther t - x| ≤ (t : ℤ) - (t₀ : ℤ)) →
      2 * |x|.toNat ≤ l.foldl (fun a t => min a (t + |posAt wOther t|.toNat)) acc := by
    intro acc l hacc hl
    induction l generalizing acc with
    | nil => exact hacc
    | cons t ts ih =>
      simp only [List.foldl_cons]
      apply ih
      · apply le_min hacc
        have ht := hl t (by simp)
        -- By triangle inequality: |x| ≤ |posAt wOther t - x| + |posAt wOther t| ≤ (t - t₀) + |posAt wOther t|
        -- Hence t + |posAt wOther t| ≥ t₀ + |x| ≥ 2 |x|!
        have htri : |x| ≤ |posAt wOther t - x| + |posAt wOther t| := by
          have := abs_add_le (x - posAt wOther t) (posAt wOther t)
          rw [sub_add_cancel, abs_sub_comm] at this
          exact this
        have h1 : (t₀ : ℤ) + |x| ≤ (t : ℤ) + |posAt wOther t| := by linarith [ht.2]
        omega
      · intro t' ht'
        exact hl t' (List.mem_cons_of_mem t ht')
  apply hstep _ _ hinit
  intro t ht
  simp only [List.mem_filter, decide_eq_true_eq] at ht
  exact ht.2

/-- Exact completion time (both agents back at `0` after finding particle at `x`). -/
def completionTime (w₁ w₂ : Traj) (x : ℤ) : ℕ :=
  match firstHitOpt w₁ x, firstHitOpt w₂ x with
  | some t₁, some t₂ =>
    if t₁ < t₂ then interceptTime w₂ x t₁
    else if t₂ < t₁ then interceptTime w₁ x t₂
    else t₁ + |x|.toNat
  | some t₁, none => interceptTime w₂ x t₁
  | none, some t₂ => interceptTime w₁ x t₂
  | none, none => 0

private lemma firstHitOpt_ge_abs {w : Traj} {x : ℤ} {t : ℕ} (h : firstHitOpt w x = some t) :
    |x|.toNat ≤ t := by
  unfold firstHitOpt at h
  have hpred := List.find?_some h
  simp only [decide_eq_true_eq] at hpred
  have habs := posAt_abs_le_time w t
  rw [hpred] at habs
  omega

/-- Pointwise speed-of-light lower bound: every covered cell `x` takes at least `2 |x|` steps. -/
theorem completionTime_ge_two_abs {w₁ w₂ : Traj} {x : ℤ}
    (hcov : (firstHitOpt w₁ x).isSome ∨ (firstHitOpt w₂ x).isSome) :
    2 * |x|.toNat ≤ completionTime w₁ w₂ x := by
  unfold completionTime
  cases h1 : firstHitOpt w₁ x with
  | none =>
    cases h2 : firstHitOpt w₂ x with
    | none => simp [h1, h2] at hcov
    | some t₂ =>
      exact interceptTime_ge_two_abs w₁ x t₂ (firstHitOpt_ge_abs h2)
  | some t₁ =>
    cases h2 : firstHitOpt w₂ x with
    | none =>
      exact interceptTime_ge_two_abs w₂ x t₁ (firstHitOpt_ge_abs h1)
    | some t₂ =>
      dsimp only
      split_ifs
      · exact interceptTime_ge_two_abs w₂ x t₁ (firstHitOpt_ge_abs h1)
      · exact interceptTime_ge_two_abs w₁ x t₂ (firstHitOpt_ge_abs h2)
      · have := firstHitOpt_ge_abs h1; omega

/-- Expected find-and-return-to-0 time for nominal trajectories `(w₁, w₂)` under `D`. -/
def expectedReturnTime {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (w₁ w₂ : Traj) : ℚ :=
  ∑ x ∈ Finset.Icc bounds.1 bounds.2, D.prob x * (completionTime w₁ w₂ x : ℚ)

/-- Expected distance `E[|X|]` from the origin `0`. -/
def expectedAbs {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : ℚ :=
  ∑ x ∈ Finset.Icc bounds.1 bounds.2, D.prob x * (|x|.toNat : ℚ)

/-- **Universal Speed-of-Light / Wireless-Communication Lower Bound**:
For EVERY pair of covering trajectories `(w₁, w₂)`, `expectedReturnTime D w₁ w₂ ≥ 2 · E[|X|]`. -/
theorem expectedReturnTime_ge_two_E_abs {bounds : ℤ × ℤ} (D : DiscreteDist bounds)
    (w₁ w₂ : Traj) (hcov : CoversPair bounds w₁ w₂) :
    2 * expectedAbs D ≤ expectedReturnTime D w₁ w₂ := by
  unfold expectedAbs expectedReturnTime
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun x hx => ?_)
  simp only [Finset.mem_Icc] at hx
  have hct := completionTime_ge_two_abs (hcov x hx.1 hx.2)
  have hctQ : (2 : ℚ) * (|x|.toNat : ℚ) ≤ (completionTime w₁ w₂ x : ℚ) := by
    exact_mod_cast hct
  have hp := D.nonneg x
  nlinarith

end FindingRandomParticle.TwoPeople
