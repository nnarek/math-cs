module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# N-Person 1D Discrete Particle Search — Problem Statement

## Problem Setup
A particle is hidden at an unknown integer cell `X ∈ [a, b] ⊂ ℤ` drawn from a known
finite discrete probability distribution `D`.

`N ≥ 1` searchers all start at cell `0` at time `t = 0`. They agree on deterministic
trajectories `Y : Fin N → ParityTraj` beforehand, cannot communicate unless they occupy
the same cell at the same time, and cannot leave marks or hints in cells.

Each searcher moves by unit steps `±1` while away from `0` (and may pause at `0` for
even durations before starting another excursion or stay permanently at `0` once finished).
This is captured by `ParityTraj`:
1. Every step is in `{-1, 0, +1}`.
2. Whenever `posAt w t ≠ 0`, `posAt w t % 2 = (t : ℤ) % 2`.
   (In particular, every pure `±1` unit-step trajectory ending at `0` is a `ParityTraj`,
   and no `ParityTraj` can ever stay still at a nonzero cell.)
3. Every trajectory ends at `0` (`steps.sum = 0`), after which it stays at `0`.

## Stopping Condition (Full-Return with Optimal Interception)
The search finishes when the particle has been discovered **and all `N` searchers have
returned to cell `0`**. Once the first searcher discovers the particle at cell `x` at
time `t₀ = firstVisitN Y x`, the finder can move at speed `1` to intercept any other
searcher `j` at some time `t ≥ t₀` with `|posAt (Y j) t - x| ≤ t - t₀`, after which
both walk straight back to `0` arriving at time `t + |posAt (Y j) t|`.

Equivalently, searcher `j`'s earliest possible return-to-`0` time once `x` is found at `t₀` is
`agentCompletion (Y j) x t₀ = min { t + |posAt (Y j) t| | t ≥ t₀, |posAt (Y j) t - x| ≤ t - t₀ }`,
and the overall completion time is
`completionTimeN Y x = max_{j : Fin N} agentCompletion (Y j) x t₀`.

The objective is to minimize the expected completion time
`expectedReturnTimeN D Y = ∑_{x ∈ [a, b]} D.prob x * completionTimeN Y x`.
-/

namespace FindingRandomParticle.NPeople

/-- A finite discrete probability distribution supported on `[bounds.1, bounds.2] ⊂ ℤ`. -/
structure DiscreteDist (bounds : ℤ × ℤ) where
  prob : ℤ → ℚ
  nonneg : ∀ x : ℤ, 0 ≤ prob x
  support_subset : ∀ x : ℤ, x < bounds.1 ∨ bounds.2 < x → prob x = 0
  sum_one : ((Int.range bounds.1 (bounds.2 + 1)).map prob).sum = 1

/-- The list of all integer cells in `[bounds.1, bounds.2]` with positive probability. -/
def supportList {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : List ℤ :=
  (Int.range bounds.1 (bounds.2 + 1)).filter (fun x => decide (D.prob x ≠ 0))

private lemma mem_supportList_iff {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (x : ℤ) :
    x ∈ supportList D ↔ bounds.1 ≤ x ∧ x ≤ bounds.2 ∧ D.prob x ≠ 0 := by
  simp only [supportList, List.mem_filter, Int.mem_range_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩

private lemma prob_pos_of_mem_support {bounds : ℤ × ℤ} (D : DiscreteDist bounds) {x : ℤ}
    (hx : x ∈ supportList D) : 0 < D.prob x := by
  have hne : D.prob x ≠ 0 := ((mem_supportList_iff D x).mp hx).2.2
  exact lt_of_le_of_ne (D.nonneg x) (Ne.symm hne)

private lemma supportList_nonempty {bounds : ℤ × ℤ} (D : DiscreteDist bounds) :
    supportList D ≠ [] := by
  intro h
  have hzero : ∀ x ∈ Int.range bounds.1 (bounds.2 + 1), D.prob x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ supportList D := by
      rw [supportList, List.mem_filter]
      exact ⟨hx, by simp [hne]⟩
    rw [h] at hmem
    exact List.not_mem_nil hmem
  have hsum : ((Int.range bounds.1 (bounds.2 + 1)).map D.prob).sum = 0 := by
    apply List.sum_eq_zero
    intro q hq
    rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
    exact hzero x hx
  have h1 := D.sum_one
  linarith

/-- Position at time `t` for a step list (stays at `steps.sum` after `steps.length`). -/
def posOfSteps (steps : List ℤ) (t : ℕ) : ℤ :=
  (steps.take t).sum

/-- A parity-consistent unit-step trajectory starting and ending at `0`.
    Every pure `±1` trajectory returning to `0` is a `ParityTraj`, and `ParityTraj`
    is closed under the clamped 2-agent envelope and finite-horizon truncation. -/
structure ParityTraj where
  steps : List ℤ
  step_valid : ∀ s ∈ steps, s = -1 ∨ s = 0 ∨ s = 1
  parity_away : ∀ t : ℕ, posOfSteps steps t ≠ 0 → posOfSteps steps t % 2 = (t : ℤ) % 2
  ends_at_zero : steps.sum = 0

/-- Position of a `ParityTraj` at time `t : ℕ`. -/
def posAt (w : ParityTraj) (t : ℕ) : ℤ :=
  posOfSteps w.steps t

/-- The idle trajectory staying at `0` for all `t`. -/
def idleTraj : ParityTraj where
  steps := []
  step_valid := by intro s hs; exact absurd hs (List.not_mem_nil)
  parity_away := by intro t ht; simp [posOfSteps] at ht
  ends_at_zero := rfl

private lemma posAt_zero (w : ParityTraj) : posAt w 0 = 0 := by
  simp [posAt, posOfSteps]

private lemma posAt_idle (t : ℕ) : posAt idleTraj t = 0 := by
  simp [posAt, posOfSteps, idleTraj]

private lemma posAt_ge_len (w : ParityTraj) {t : ℕ} (ht : w.steps.length ≤ t) :
    posAt w t = 0 := by
  simp [posAt, posOfSteps, List.take_of_length_le ht, w.ends_at_zero]

private lemma posAt_succ (w : ParityTraj) (t : ℕ) :
    posAt w (t + 1) = posAt w t + if h : t < w.steps.length then w.steps[t] else 0 := by
  simp only [posAt, posOfSteps]
  by_cases h : t < w.steps.length
  · rw [dif_pos h, List.take_succ_eq_append_getElem h, List.sum_append, List.sum_singleton]
  · rw [dif_neg h, add_zero]
    have hge : w.steps.length ≤ t := Nat.le_of_not_lt h
    rw [List.take_of_length_le (Nat.le_succ_of_le hge), List.take_of_length_le hge]

private lemma posAt_step_bound (w : ParityTraj) (t : ℕ) :
    |posAt w (t + 1) - posAt w t| ≤ 1 := by
  rw [posAt_succ]
  split_ifs with h
  · have hmem : w.steps[t] ∈ w.steps := List.getElem_mem h
    rcases w.step_valid _ hmem with hs | hs | hs <;> simp [hs]
  · simp

/-- No `ParityTraj` can ever pause (`step = 0`) while at a nonzero position. -/
lemma no_stay_away (w : ParityTraj) (t : ℕ) (hne : posAt w t ≠ 0) :
    posAt w (t + 1) ≠ posAt w t := by
  intro heq
  have h1 := w.parity_away t hne
  have hne' : posAt w (t + 1) ≠ 0 := by rw [heq]; exact hne
  have h2 : posAt w (t + 1) % 2 = ((t + 1 : ℕ) : ℤ) % 2 := w.parity_away (t + 1) hne'
  rw [heq] at h2
  have h3 : (t : ℤ) % 2 = ((t + 1 : ℕ) : ℤ) % 2 := h1.symm.trans h2
  omega

/-- 1-Lipschitzness of any `ParityTraj` forward in time. -/
lemma posAt_lipschitz_le (w : ParityTraj) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    |posAt w t₂ - posAt w t₁| ≤ (t₂ : ℤ) - (t₁ : ℤ) := by
  induction h with
  | refl => simp
  | @step k hk ih =>
    have hstep := posAt_step_bound w k
    have htri : |posAt w (k + 1) - posAt w t₁| ≤
        |posAt w (k + 1) - posAt w k| + |posAt w k - posAt w t₁| := by
      have : posAt w (k + 1) - posAt w t₁ =
          (posAt w (k + 1) - posAt w k) + (posAt w k - posAt w t₁) := by ring
      rw [this]
      exact abs_add_le _ _
    -- `induction` yields `k.succ`, while `hstep`/`htri` use `k + 1`; restate to align atoms.
    show |posAt w (k + 1) - posAt w t₁| ≤ ((k + 1 : ℕ) : ℤ) - (t₁ : ℤ)
    omega

/-- Symmetric 1-Lipschitzness of any `ParityTraj`. -/
lemma posAt_lipschitz (w : ParityTraj) (t₁ t₂ : ℕ) :
    |posAt w t₁ - posAt w t₂| ≤ |(t₁ : ℤ) - (t₂ : ℤ)| := by
  rcases le_total t₁ t₂ with h | h
  · have h1 := posAt_lipschitz_le w h
    rw [abs_sub_comm (posAt w t₁) (posAt w t₂)]
    have h2 : |(t₁ : ℤ) - (t₂ : ℤ)| = (t₂ : ℤ) - (t₁ : ℤ) := by
      rw [abs_of_nonpos] <;> omega
    omega
  · have h1 := posAt_lipschitz_le w h
    have h2 : |(t₁ : ℤ) - (t₂ : ℤ)| = (t₁ : ℤ) - (t₂ : ℤ) := by
      rw [abs_of_nonneg]; omega
    omega

private lemma posAt_abs_le (w : ParityTraj) (t : ℕ) : |posAt w t| ≤ (t : ℤ) := by
  have h := posAt_lipschitz_le w (Nat.zero_le t)
  rw [posAt_zero] at h
  simpa using h

/-- Discrete Intermediate Value Theorem (upward): if a 1-Lipschitz integer trajectory
    starts at `≤ x` and reaches `≥ x` at time `t`, it hits `x` at some time `s ≤ t`. -/
lemma discrete_IVT_up (w : ParityTraj) (x : ℤ) (t : ℕ)
    (h0 : posAt w 0 ≤ x) (ht : x ≤ posAt w t) :
    ∃ s : ℕ, s ≤ t ∧ posAt w s = x := by
  induction t with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 ht⟩
  | succ k ih =>
    by_cases hk : x ≤ posAt w k
    · rcases ih hk with ⟨s, hs, hxs⟩
      exact ⟨s, Nat.le_succ_of_le hs, hxs⟩
    · have hstep := posAt_step_bound w k
      have hpos : posAt w (k + 1) = x := by
        have hlt : posAt w k < x := not_le.mp hk
        have hle1 : posAt w (k + 1) - posAt w k ≤ 1 := (abs_le.mp hstep).2
        omega
      exact ⟨k + 1, le_rfl, hpos⟩

/-- Discrete Intermediate Value Theorem (downward): if a 1-Lipschitz integer trajectory
    starts at `≥ x` and reaches `≤ x` at time `t`, it hits `x` at some time `s ≤ t`. -/
lemma discrete_IVT_down (w : ParityTraj) (x : ℤ) (t : ℕ)
    (h0 : x ≤ posAt w 0) (ht : posAt w t ≤ x) :
    ∃ s : ℕ, s ≤ t ∧ posAt w s = x := by
  induction t with
  | zero => exact ⟨0, le_rfl, le_antisymm ht h0⟩
  | succ k ih =>
    by_cases hk : posAt w k ≤ x
    · rcases ih hk with ⟨s, hs, hxs⟩
      exact ⟨s, Nat.le_succ_of_le hs, hxs⟩
    · have hstep := posAt_step_bound w k
      have hpos : posAt w (k + 1) = x := by
        have hgt : x < posAt w k := not_le.mp hk
        have hge1 : -1 ≤ posAt w (k + 1) - posAt w k := (abs_le.mp hstep).1
        omega
      exact ⟨k + 1, le_rfl, hpos⟩

/-- An `N`-person strategy profile: one `ParityTraj` per searcher `i : Fin N`. -/
abbrev StrategyN (N : ℕ) := Fin N → ParityTraj

/-- Maximum trajectory length among all `N` agents. -/
def maxLenN {N : ℕ} (Y : StrategyN N) : ℕ :=
  (List.finRange N).foldl (fun acc i => max acc (Y i).steps.length) 0

private lemma le_maxLenN {N : ℕ} (Y : StrategyN N) (i : Fin N) :
    (Y i).steps.length ≤ maxLenN Y := by
  have hgen : ∀ (l : List (Fin N)) (acc : ℕ),
      (∀ j ∈ l, (Y j).steps.length ≤ l.foldl (fun a k => max a (Y k).steps.length) acc) ∧
      acc ≤ l.foldl (fun a k => max a (Y k).steps.length) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rcases ih (max acc (Y hd).steps.length) with ⟨h1, h2⟩
      refine ⟨?_, le_trans (le_max_left _ _) h2⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | htl
      · exact le_trans (le_max_right _ _) h2
      · exact h1 j htl
  exact (hgen (List.finRange N) 0).1 i (List.mem_finRange i)

/-- A strategy `Y` covers cell `x` if some agent visits `x` at some time `t ≤ maxLenN Y`. -/
def coversCellN {N : ℕ} (Y : StrategyN N) (x : ℤ) : Prop :=
  ∃ (i : Fin N) (t : ℕ), t ≤ maxLenN Y ∧ posAt (Y i) t = x

/-- A strategy `Y` covers a distribution `D` if it covers every cell in `supportList D`. -/
def CoversDistN {bounds : ℤ × ℤ} {N : ℕ} (D : DiscreteDist bounds) (Y : StrategyN N) : Prop :=
  ∀ x ∈ supportList D, coversCellN Y x

/-- Computable first visit time to cell `x` by any agent in `Y` (returns `maxLenN Y + 1` if unvisited). -/
def firstVisitN {N : ℕ} (Y : StrategyN N) (x : ℤ) : ℕ :=
  match (List.range (maxLenN Y + 1)).find? (fun t =>
      (List.finRange N).any (fun i => decide (posAt (Y i) t = x))) with
  | some t => t
  | none => maxLenN Y + 1

private lemma firstVisitN_spec {N : ℕ} (Y : StrategyN N) (x : ℤ) (hcov : coversCellN Y x) :
    firstVisitN Y x ≤ maxLenN Y ∧
    (∃ i : Fin N, posAt (Y i) (firstVisitN Y x) = x) ∧
    (∀ (t : ℕ) (i : Fin N), posAt (Y i) t = x → firstVisitN Y x ≤ t) := by
  rcases hcov with ⟨i₀, t₀, ht₀, hpos₀⟩
  let P : ℕ → Bool := fun t => (List.finRange N).any (fun i => decide (posAt (Y i) t = x))
  have hex : ∃ t ∈ List.range (maxLenN Y + 1), P t = true := by
    refine ⟨t₀, List.mem_range.mpr (Nat.lt_succ_of_le ht₀), ?_⟩
    simp only [P, List.any_eq_true, decide_eq_true_eq]
    exact ⟨i₀, List.mem_finRange i₀, hpos₀⟩
  have hsome : ((List.range (maxLenN Y + 1)).find? P).isSome :=
    List.find?_isSome.mpr hex
  rcases Option.isSome_iff_exists.mp hsome with ⟨t₁, ht₁⟩
  have hfv : firstVisitN Y x = t₁ := by simp [firstVisitN, P, ht₁]
  rw [hfv]
  have hPt₁ : P t₁ = true := List.find?_some ht₁
  have hmem₁ : t₁ ∈ List.range (maxLenN Y + 1) := List.mem_of_find?_eq_some ht₁
  refine ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hmem₁), ?_, ?_⟩
  · simp only [P, List.any_eq_true, decide_eq_true_eq] at hPt₁
    rcases hPt₁ with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  · intro t i hit
    by_contra hlt
    have hlt' : t < t₁ := Nat.lt_of_not_le hlt
    have ht_range : t < maxLenN Y + 1 := Nat.lt_trans hlt' (List.mem_range.mp hmem₁)
    -- `find?` returns the first matching element in `List.range (maxLenN Y + 1)`
    have hfalse : P t = false := by
      have := List.find?_eq_some_iff_append.mp ht₁
      rcases this with ⟨_, l₁, l₂, hEq, hnot⟩
      have ht_in_l₁ : t ∈ l₁ := by
        have hidx : (List.range (maxLenN Y + 1))[t]? = some t := by
          rw [List.getElem?_range ht_range]
        have hlen₁ : l₁.length = t₁ := by
          have h1 : (l₁ ++ t₁ :: l₂)[l₁.length]? = some t₁ := by simp
          rw [← hEq] at h1
          have hlt_len : l₁.length < maxLenN Y + 1 := by
            have := congrArg List.length hEq
            simp at this
            omega
          rw [List.getElem?_range hlt_len] at h1
          exact Option.some.inj h1
        have h2 : (l₁ ++ t₁ :: l₂)[t]? = some t := by rw [← hEq]; exact hidx
        rw [List.getElem?_append_left (by omega)] at h2
        exact List.mem_of_getElem? h2
      simpa using hnot t ht_in_l₁
    have htrue : P t = true := by
      simp only [P, List.any_eq_true, decide_eq_true_eq]
      exact ⟨i, List.mem_finRange i, hit⟩
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue

/-- Light-cone interception predicate: agent `w` can be intercepted at time `t ≥ t₀`
    by a messenger starting from `(x, t₀)` at speed `1`. -/
def canIntercept (w : ParityTraj) (x : ℤ) (t₀ t : ℕ) : Bool :=
  decide (t₀ ≤ t ∧ |posAt w t - x| ≤ (t : ℤ) - (t₀ : ℤ))

/-- Return-to-`0` time of agent `w` if intercepted at time `t`: `t + |posAt w t|`. -/
def returnCostAt (w : ParityTraj) (t : ℕ) : ℕ :=
  t + (posAt w t).natAbs

/-- Earliest return-to-`0` time of agent `w` once the particle at `x` is found at `t₀`.
    The search horizon `B = max w.steps.length (t₀ + x.natAbs)` is always sufficient
    because at `t = B` we have `posAt w B = 0` and `|0 - x| = x.natAbs ≤ B - t₀`. -/
def agentCompletion (w : ParityTraj) (x : ℤ) (t₀ : ℕ) : ℕ :=
  let B := max w.steps.length (t₀ + x.natAbs)
  let cands := (List.range (B + 1)).filter (fun t => canIntercept w x t₀ t)
  cands.foldl (fun acc t => min acc (returnCostAt w t)) B

private lemma agentCompletion_le_of_intercept (w : ParityTraj) (x : ℤ) (t₀ t : ℕ)
    (ht₀ : t₀ ≤ t) (hcone : |posAt w t - x| ≤ (t : ℤ) - (t₀ : ℤ)) :
    agentCompletion w x t₀ ≤ returnCostAt w t := by
  let B := max w.steps.length (t₀ + x.natAbs)
  by_cases htB : t ≤ B
  · have hmem : t ∈ (List.range (B + 1)).filter (fun s => canIntercept w x t₀ s) := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨Nat.lt_succ_of_le htB, by simp [canIntercept, ht₀, hcone]⟩
    have hfold : ∀ (l : List ℕ) (acc : ℕ),
        (∀ s ∈ l, l.foldl (fun a u => min a (returnCostAt w u)) acc ≤ returnCostAt w s) ∧
        l.foldl (fun a u => min a (returnCostAt w u)) acc ≤ acc := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc
        rcases ih (min acc (returnCostAt w hd)) with ⟨h1, h2⟩
        refine ⟨?_, le_trans h2 (min_le_left _ _)⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact le_trans h2 (min_le_right _ _)
        · exact h1 s htl
    exact (hfold _ B).1 t hmem
  · have hlt : B < t := Nat.lt_of_not_le htB
    have hfold_le : ∀ (l : List ℕ) (acc : ℕ),
        l.foldl (fun a u => min a (returnCostAt w u)) acc ≤ acc := by
      intro l
      induction l with
      | nil => intro acc; exact le_rfl
      | cons hd tl ih => intro acc; exact le_trans (ih _) (min_le_left _ _)
    have hleB : agentCompletion w x t₀ ≤ B := hfold_le _ B
    have hcost : B ≤ returnCostAt w t := by simp only [returnCostAt]; omega
    exact le_trans hleB hcost

private lemma agentCompletion_exists_witness (w : ParityTraj) (x : ℤ) (t₀ : ℕ) :
    ∃ t : ℕ, t₀ ≤ t ∧ |posAt w t - x| ≤ (t : ℤ) - (t₀ : ℤ) ∧
      returnCostAt w t = agentCompletion w x t₀ := by
  let B := max w.steps.length (t₀ + x.natAbs)
  have hB_pos : posAt w B = 0 := posAt_ge_len w (le_max_left _ _)
  have hB_cost : returnCostAt w B = B := by simp [returnCostAt, hB_pos]
  have hB_cone : |posAt w B - x| ≤ (B : ℤ) - (t₀ : ℤ) := by
    have hB_natAbs : t₀ + x.natAbs ≤ B := le_max_right _ _
    rw [hB_pos]; simp only [zero_sub, abs_neg, Int.abs_eq_natAbs]; omega
  have hB_ge : t₀ ≤ B := le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      (∀ s ∈ l, canIntercept w x t₀ s = true) →
      (∃ u : ℕ, canIntercept w x t₀ u = true ∧ returnCostAt w u = acc) →
      ∃ t : ℕ, canIntercept w x t₀ t = true ∧
        returnCostAt w t = l.foldl (fun a s => min a (returnCostAt w s)) acc := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons hd tl ih =>
      intro acc hl hacc
      apply ih (min acc (returnCostAt w hd))
      · intro s hs; exact hl s (List.mem_cons_of_mem _ hs)
      · rcases le_total acc (returnCostAt w hd) with hle | hle
        · rw [min_eq_left hle]; exact hacc
        · rw [min_eq_right hle]
          exact ⟨hd, hl hd List.mem_cons_self, rfl⟩
  rcases hgen ((List.range (B + 1)).filter (fun t => canIntercept w x t₀ t)) B
    (fun s hs => (List.mem_filter.mp hs).2)
    ⟨B, by simp [canIntercept, hB_ge, hB_cone], hB_cost⟩ with ⟨t, ht_int, ht_eq⟩
  simp only [canIntercept, decide_eq_true_eq] at ht_int
  exact ⟨t, ht_int.1, ht_int.2, ht_eq⟩

/-- Exact completion time of an `N`-person strategy `Y` when the particle is at `x`. -/
def completionTimeN {N : ℕ} (Y : StrategyN N) (x : ℤ) : ℕ :=
  let t₀ := firstVisitN Y x
  (List.finRange N).foldl (fun acc j => max acc (agentCompletion (Y j) x t₀)) 0

private lemma agentCompletion_le_completionTimeN {N : ℕ} (Y : StrategyN N) (x : ℤ) (j : Fin N) :
    agentCompletion (Y j) x (firstVisitN Y x) ≤ completionTimeN Y x := by
  have hgen : ∀ (l : List (Fin N)) (acc : ℕ),
      (∀ k ∈ l, agentCompletion (Y k) x (firstVisitN Y x) ≤
          l.foldl (fun a u => max a (agentCompletion (Y u) x (firstVisitN Y x))) acc) ∧
      acc ≤ l.foldl (fun a u => max a (agentCompletion (Y u) x (firstVisitN Y x))) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rcases ih (max acc (agentCompletion (Y hd) x (firstVisitN Y x))) with ⟨h1, h2⟩
      refine ⟨?_, le_trans (le_max_left _ _) h2⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | htl
      · exact le_trans (le_max_right _ _) h2
      · exact h1 k htl
  exact (hgen (List.finRange N) 0).1 j (List.mem_finRange j)

private lemma completionTimeN_le {N : ℕ} (Y : StrategyN N) (x : ℤ) (M : ℕ)
    (h : ∀ j : Fin N, agentCompletion (Y j) x (firstVisitN Y x) ≤ M) :
    completionTimeN Y x ≤ M := by
  have hgen : ∀ (l : List (Fin N)) (acc : ℕ), acc ≤ M →
      l.foldl (fun a u => max a (agentCompletion (Y u) x (firstVisitN Y x))) acc ≤ M := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih =>
      intro acc ha
      exact ih (max acc (agentCompletion (Y hd) x (firstVisitN Y x))) (max_le ha (h hd))
  exact hgen (List.finRange N) 0 (Nat.zero_le M)

/-- Expected full-return completion time `E[T(X | Y)]` over `D`. -/
def expectedReturnTimeN {bounds : ℤ × ℤ} {N : ℕ}
    (D : DiscreteDist bounds) (Y : StrategyN N) : ℚ :=
  ((Int.range bounds.1 (bounds.2 + 1)).map (fun x =>
    D.prob x * (completionTimeN Y x : ℚ))).sum

/-- Expected distance from origin `E[|X|]`. -/
def expectedAbsDist {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : ℚ :=
  ((Int.range bounds.1 (bounds.2 + 1)).map (fun x =>
    D.prob x * (x.natAbs : ℚ))).sum

/-- Universal wireless lower bound: even with instantaneous remote communication,
    every covering strategy needs at least `2 * |x|` time for cell `x`, hence `E[T] ≥ 2 * E[|X|]`. -/
lemma completionTimeN_ge_two_abs {N : ℕ} (hN : 0 < N) (Y : StrategyN N) (x : ℤ)
    (hcov : coversCellN Y x) :
    2 * x.natAbs ≤ completionTimeN Y x := by
  rcases firstVisitN_spec Y x hcov with ⟨_, ⟨i₀, hi₀⟩, _⟩
  have h1 : x.natAbs ≤ firstVisitN Y x := by
    have habs := posAt_abs_le (Y i₀) (firstVisitN Y x)
    rw [hi₀, Int.abs_eq_natAbs] at habs
    omega
  rcases agentCompletion_exists_witness (Y i₀) x (firstVisitN Y x) with ⟨t, ht₀, hcone, hEq⟩
  have h2 : firstVisitN Y x + x.natAbs ≤ returnCostAt (Y i₀) t := by
    simp only [returnCostAt]
    have htri : |x| - |posAt (Y i₀) t| ≤ |posAt (Y i₀) t - x| := by
      have := abs_sub_abs_le_abs_sub x (posAt (Y i₀) t)
      rw [abs_sub_comm] at this
      exact this
    rw [Int.abs_eq_natAbs x, Int.abs_eq_natAbs (posAt (Y i₀) t)] at htri
    omega
  have h3 : agentCompletion (Y i₀) x (firstVisitN Y x) ≤ completionTimeN Y x :=
    agentCompletion_le_completionTimeN Y x i₀
  omega

/-- Global optimality of an `N`-person strategy `Y*` over ALL covering `N`-person `ParityTraj` profiles. -/
def IsGloballyOptimalN {bounds : ℤ × ℤ} {N : ℕ}
    (D : DiscreteDist bounds) (Y_opt : StrategyN N) : Prop :=
  CoversDistN D Y_opt ∧
  ∀ Y : StrategyN N, CoversDistN D Y → expectedReturnTimeN D Y_opt ≤ expectedReturnTimeN D Y

/-- Universal wireless lower bound in expectation: `2 * E[|X|] ≤ E[T(X | Y)]`. -/
theorem wireless_lower_bound {bounds : ℤ × ℤ} {N : ℕ} (hN : 0 < N)
    (D : DiscreteDist bounds) (Y : StrategyN N) (hcov : CoversDistN D Y) :
    2 * expectedAbsDist D ≤ expectedReturnTimeN D Y := by
  have hlist : ∀ l : List ℤ,
      (∀ x ∈ l, x ∈ Int.range bounds.1 (bounds.2 + 1)) →
      2 * (l.map (fun x => D.prob x * (x.natAbs : ℚ))).sum ≤
      (l.map (fun x => D.prob x * (completionTimeN Y x : ℚ))).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons]
      have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      have hx_term : 2 * (D.prob x * (x.natAbs : ℚ)) ≤
          D.prob x * (completionTimeN Y x : ℚ) := by
        by_cases hp : D.prob x = 0
        · simp [hp]
        · have hx_mem : x ∈ supportList D := by
            rw [supportList, List.mem_filter]
            exact ⟨hl x List.mem_cons_self, by simp [hp]⟩
          have hge : 2 * x.natAbs ≤ completionTimeN Y x :=
            completionTimeN_ge_two_abs hN Y x (hcov x hx_mem)
          have hgeQ : (2 : ℚ) * (x.natAbs : ℚ) ≤ (completionTimeN Y x : ℚ) := by
            exact_mod_cast hge
          have hnn : 0 ≤ D.prob x := D.nonneg x
          nlinarith
      linarith
  exact hlist (Int.range bounds.1 (bounds.2 + 1)) (fun _ h => h)

end FindingRandomParticle.NPeople
