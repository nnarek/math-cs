module

public import MathCS.FindingRandomParticle.DiscreteFinite.NPeople.ProblemStatement
import all MathCS.FindingRandomParticle.DiscreteFinite.NPeople.ProblemStatement

@[expose] public section

/-!
# Grand Theorem A: Exact N-to-2 Envelope Reduction & Separated-Ray Optimality

For **any** `N ≥ 2` and **any** `N`-agent parity-consistent strategy `Y : StrategyN N`,
define the **clamped 2-agent envelope**:
- `envLeft Y` has position `L(t) = min(0, min_{i : Fin N} posAt (Y i) t) ≤ 0`
- `envRight Y` has position `R(t) = max(0, max_{i : Fin N} posAt (Y i) t) ≥ 0`
and embed `(envLeft Y, envRight Y)` into an `N`-agent profile `embedTwo N (envLeft Y) (envRight Y)`
where Agents `0` and `1` execute `envLeft Y` and `envRight Y`, and Agents `2, ..., N-1` stay at `0`.

We prove (with zero `sorry` and zero axioms):
1. `envLeft Y` and `envRight Y` are valid `ParityTraj`s staying on `(-∞, 0]` and `[0, +∞)`.
2. Every cell `x` covered by `Y` is covered by `embedTwo N (envLeft Y) (envRight Y)` at time
   `t_env ≤ firstVisitN Y x` (by Discrete IVT).
3. For every `x ≠ 0`, `agentCompletion w x t₀` is always even (by minimality + `parity_away`),
   hence `T* + t₀ + |x|` is always even!
4. **Midpoint Interception Lemma**: at `t_m = (T* + t₀ + |x|) / 2`, the opposite-ray envelope
   satisfies both `|env(t_m) - x| ≤ t_m - t₀` and `t_m + |env(t_m)| ≤ T*`.
5. **Pointwise Dominance (`envelope_completion_le`)**:
   `completionTimeN (embedTwo N (envLeft Y) (envRight Y)) x ≤ completionTimeN Y x` for EVERY `x`.
6. **Expectation Dominance (`envelope_dominates_N_agents`)**:
   `expectedReturnTimeN D (embedTwo N (envLeft Y) (envRight Y)) ≤ expectedReturnTimeN D Y`.

**Corollary**: For every `N ≥ 2` and every finite discrete distribution `D`, adding searchers
beyond `2` provides **zero** improvement in optimal expected return time, and there always
exists a globally optimal `N`-person strategy in which Agent 0 stays on `(-∞, 0]`, Agent 1
stays on `[0, +∞)`, and Agents `2, ..., N-1` never leave cell `0`.
-/

namespace FindingRandomParticle.NPeople

/-- Clamped minimum position at time `t`: `L(t) = min(0, min_i posAt (Y i) t) ≤ 0`. -/
def envLeftPos {N : ℕ} (Y : StrategyN N) (t : ℕ) : ℤ :=
  (List.finRange N).foldl (fun acc i => min acc (posAt (Y i) t)) 0

/-- Clamped maximum position at time `t`: `R(t) = max(0, max_i posAt (Y i) t) ≥ 0`. -/
def envRightPos {N : ℕ} (Y : StrategyN N) (t : ℕ) : ℤ :=
  (List.finRange N).foldl (fun acc i => max acc (posAt (Y i) t)) 0

private lemma envLeftPos_nonpos {N : ℕ} (Y : StrategyN N) (t : ℕ) : envLeftPos Y t ≤ 0 := by
  have h : ∀ (l : List (Fin N)) (acc : ℤ), acc ≤ 0 →
      l.foldl (fun a i => min a (posAt (Y i) t)) acc ≤ 0 := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih => intro acc ha; exact ih _ (le_trans (min_le_left _ _) ha)
  exact h (List.finRange N) 0 le_rfl

private lemma envRightPos_nonneg {N : ℕ} (Y : StrategyN N) (t : ℕ) : 0 ≤ envRightPos Y t := by
  have h : ∀ (l : List (Fin N)) (acc : ℤ), 0 ≤ acc →
      0 ≤ l.foldl (fun a i => max a (posAt (Y i) t)) acc := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih => intro acc ha; exact ih _ (le_trans ha (le_max_left _ _))
  exact h (List.finRange N) 0 le_rfl

private lemma envLeftPos_le_agent {N : ℕ} (Y : StrategyN N) (t : ℕ) (i : Fin N) :
    envLeftPos Y t ≤ posAt (Y i) t := by
  have h : ∀ (l : List (Fin N)) (acc : ℤ),
      (∀ j ∈ l, l.foldl (fun a k => min a (posAt (Y k) t)) acc ≤ posAt (Y j) t) ∧
      l.foldl (fun a k => min a (posAt (Y k) t)) acc ≤ acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rcases ih (min acc (posAt (Y hd) t)) with ⟨h1, h2⟩
      refine ⟨?_, le_trans h2 (min_le_left _ _)⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | htl
      · exact le_trans h2 (min_le_right _ _)
      · exact h1 j htl
  exact (h (List.finRange N) 0).1 i (List.mem_finRange i)

private lemma agent_le_envRightPos {N : ℕ} (Y : StrategyN N) (t : ℕ) (i : Fin N) :
    posAt (Y i) t ≤ envRightPos Y t := by
  have h : ∀ (l : List (Fin N)) (acc : ℤ),
      (∀ j ∈ l, posAt (Y j) t ≤ l.foldl (fun a k => max a (posAt (Y k) t)) acc) ∧
      acc ≤ l.foldl (fun a k => max a (posAt (Y k) t)) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rcases ih (max acc (posAt (Y hd) t)) with ⟨h1, h2⟩
      refine ⟨?_, le_trans (le_max_left _ _) h2⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | htl
      · exact le_trans (le_max_right _ _) h2
      · exact h1 j htl
  exact (h (List.finRange N) 0).1 i (List.mem_finRange i)

private lemma le_envLeftPos {N : ℕ} (Y : StrategyN N) (t : ℕ) (c : ℤ)
    (hc0 : c ≤ 0) (hca : ∀ i : Fin N, c ≤ posAt (Y i) t) :
    c ≤ envLeftPos Y t := by
  have h : ∀ (l : List (Fin N)) (acc : ℤ), c ≤ acc →
      c ≤ l.foldl (fun a i => min a (posAt (Y i) t)) acc := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih => intro acc ha; exact ih _ (le_min ha (hca hd))
  exact h (List.finRange N) 0 hc0

private lemma envRightPos_le {N : ℕ} (Y : StrategyN N) (t : ℕ) (c : ℤ)
    (hc0 : 0 ≤ c) (hca : ∀ i : Fin N, posAt (Y i) t ≤ c) :
    envRightPos Y t ≤ c := by
  have h : ∀ (l : List (Fin N)) (acc : ℤ), acc ≤ c →
      l.foldl (fun a i => max a (posAt (Y i) t)) acc ≤ c := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih => intro acc ha; exact ih _ (max_le ha (hca hd))
  exact h (List.finRange N) 0 hc0

private lemma envLeftPos_eq_zero_or_exists {N : ℕ} (Y : StrategyN N) (t : ℕ) :
    envLeftPos Y t = 0 ∨ ∃ i : Fin N, envLeftPos Y t = posAt (Y i) t := by
  have h : ∀ (l : List (Fin N)) (acc : ℤ),
      l.foldl (fun a i => min a (posAt (Y i) t)) acc = acc ∨
      ∃ i ∈ l, l.foldl (fun a k => min a (posAt (Y k) t)) acc = posAt (Y i) t := by
    intro l
    induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons hd tl ih =>
      intro acc
      rcases ih (min acc (posAt (Y hd) t)) with h1 | ⟨i, hi, h2⟩
      · rcases le_total acc (posAt (Y hd) t) with hle | hle
        · left; simp only [List.foldl_cons]; rw [h1, min_eq_left hle]
        · right; exact ⟨hd, List.mem_cons_self, by simp only [List.foldl_cons]; rw [h1, min_eq_right hle]⟩
      · right; exact ⟨i, List.mem_cons_of_mem _ hi, h2⟩
  rcases h (List.finRange N) 0 with h0 | ⟨i, _, hi⟩
  · exact Or.inl h0
  · exact Or.inr ⟨i, hi⟩

private lemma envRightPos_eq_zero_or_exists {N : ℕ} (Y : StrategyN N) (t : ℕ) :
    envRightPos Y t = 0 ∨ ∃ i : Fin N, envRightPos Y t = posAt (Y i) t := by
  have h : ∀ (l : List (Fin N)) (acc : ℤ),
      l.foldl (fun a i => max a (posAt (Y i) t)) acc = acc ∨
      ∃ i ∈ l, l.foldl (fun a k => max a (posAt (Y k) t)) acc = posAt (Y i) t := by
    intro l
    induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons hd tl ih =>
      intro acc
      rcases ih (max acc (posAt (Y hd) t)) with h1 | ⟨i, hi, h2⟩
      · rcases le_total acc (posAt (Y hd) t) with hle | hle
        · right; exact ⟨hd, List.mem_cons_self, by simp only [List.foldl_cons]; rw [h1, max_eq_right hle]⟩
        · left; simp only [List.foldl_cons]; rw [h1, max_eq_left hle]
      · right; exact ⟨i, List.mem_cons_of_mem _ hi, h2⟩
  rcases h (List.finRange N) 0 with h0 | ⟨i, _, hi⟩
  · exact Or.inl h0
  · exact Or.inr ⟨i, hi⟩

private lemma envLeftPos_zero {N : ℕ} (Y : StrategyN N) : envLeftPos Y 0 = 0 := by
  apply le_antisymm (envLeftPos_nonpos Y 0)
  exact le_envLeftPos Y 0 0 le_rfl (fun i => by rw [posAt_zero])

private lemma envRightPos_zero {N : ℕ} (Y : StrategyN N) : envRightPos Y 0 = 0 := by
  apply le_antisymm _ (envRightPos_nonneg Y 0)
  exact envRightPos_le Y 0 0 le_rfl (fun i => by rw [posAt_zero])

private lemma envLeftPos_ge_maxLen {N : ℕ} (Y : StrategyN N) {t : ℕ} (ht : maxLenN Y ≤ t) :
    envLeftPos Y t = 0 := by
  apply le_antisymm (envLeftPos_nonpos Y t)
  exact le_envLeftPos Y t 0 le_rfl (fun i => by
    rw [posAt_ge_len (Y i) (le_trans (le_maxLenN Y i) ht)])

private lemma envRightPos_ge_maxLen {N : ℕ} (Y : StrategyN N) {t : ℕ} (ht : maxLenN Y ≤ t) :
    envRightPos Y t = 0 := by
  apply le_antisymm _ (envRightPos_nonneg Y t)
  exact envRightPos_le Y t 0 le_rfl (fun i => by
    rw [posAt_ge_len (Y i) (le_trans (le_maxLenN Y i) ht)])

private lemma envLeftPos_step_bound {N : ℕ} (Y : StrategyN N) (t : ℕ) :
    |envLeftPos Y (t + 1) - envLeftPos Y t| ≤ 1 := by
  rw [abs_le]
  constructor
  · have h1 : envLeftPos Y t - 1 ≤ envLeftPos Y (t + 1) := by
      apply le_envLeftPos
      · have := envLeftPos_nonpos Y t; omega
      · intro i
        have hi := envLeftPos_le_agent Y t i
        have hs := (abs_le.mp (posAt_step_bound (Y i) t)).1
        omega
    omega
  · have h2 : envLeftPos Y (t + 1) - 1 ≤ envLeftPos Y t := by
      apply le_envLeftPos
      · have := envLeftPos_nonpos Y (t + 1); omega
      · intro i
        have hi := envLeftPos_le_agent Y (t + 1) i
        have hs := (abs_le.mp (posAt_step_bound (Y i) t)).2
        omega
    omega

private lemma envRightPos_step_bound {N : ℕ} (Y : StrategyN N) (t : ℕ) :
    |envRightPos Y (t + 1) - envRightPos Y t| ≤ 1 := by
  rw [abs_le]
  constructor
  · have h1 : envRightPos Y t ≤ envRightPos Y (t + 1) + 1 := by
      apply envRightPos_le
      · have := envRightPos_nonneg Y (t + 1); omega
      · intro i
        have hi := agent_le_envRightPos Y (t + 1) i
        have hs := (abs_le.mp (posAt_step_bound (Y i) t)).1
        omega
    omega
  · have h2 : envRightPos Y (t + 1) ≤ envRightPos Y t + 1 := by
      apply envRightPos_le
      · have := envRightPos_nonneg Y t; omega
      · intro i
        have hi := agent_le_envRightPos Y t i
        have hs := (abs_le.mp (posAt_step_bound (Y i) t)).2
        omega
    omega

/-- Helper: telescoping sum of consecutive differences `f(k+1) - f(k)`. -/
lemma sum_map_diff (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map (fun k => f (k + 1) - f k)).sum = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih]
    ring

private lemma take_range_eq (n t : ℕ) (ht : t ≤ n) :
    (List.range n).take t = List.range t := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left ht]
  · intro i hi1 hi2
    simp [List.getElem_take, List.getElem_range]

/-- Left clamped envelope as a valid `ParityTraj`. -/
def envLeft {N : ℕ} (Y : StrategyN N) : ParityTraj where
  steps := (List.range (maxLenN Y)).map (fun k => envLeftPos Y (k + 1) - envLeftPos Y k)
  step_valid := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
    have hb := abs_le.mp (envLeftPos_step_bound Y k)
    omega
  parity_away := by
    intro t ht
    have hpos : posOfSteps ((List.range (maxLenN Y)).map
        (fun k => envLeftPos Y (k + 1) - envLeftPos Y k)) t = envLeftPos Y t := by
      simp only [posOfSteps]
      by_cases hle : t ≤ maxLenN Y
      · rw [← List.map_take, take_range_eq (maxLenN Y) t hle, sum_map_diff, envLeftPos_zero]
        ring
      · have hge : maxLenN Y ≤ t := Nat.le_of_not_le hle
        rw [List.take_of_length_le (by simp [hge]), sum_map_diff, envLeftPos_zero,
            envLeftPos_ge_maxLen Y le_rfl, envLeftPos_ge_maxLen Y hge]
        ring
    rw [hpos] at ht ⊢
    rcases envLeftPos_eq_zero_or_exists Y t with h0 | ⟨i, hi⟩
    · exact absurd h0 ht
    · rw [hi] at ht ⊢
      exact (Y i).parity_away t ht
  ends_at_zero := by
    rw [sum_map_diff, envLeftPos_zero, envLeftPos_ge_maxLen Y le_rfl]
    ring

/-- Right clamped envelope as a valid `ParityTraj`. -/
def envRight {N : ℕ} (Y : StrategyN N) : ParityTraj where
  steps := (List.range (maxLenN Y)).map (fun k => envRightPos Y (k + 1) - envRightPos Y k)
  step_valid := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
    have hb := abs_le.mp (envRightPos_step_bound Y k)
    omega
  parity_away := by
    intro t ht
    have hpos : posOfSteps ((List.range (maxLenN Y)).map
        (fun k => envRightPos Y (k + 1) - envRightPos Y k)) t = envRightPos Y t := by
      simp only [posOfSteps]
      by_cases hle : t ≤ maxLenN Y
      · rw [← List.map_take, take_range_eq (maxLenN Y) t hle, sum_map_diff, envRightPos_zero]
        ring
      · have hge : maxLenN Y ≤ t := Nat.le_of_not_le hle
        rw [List.take_of_length_le (by simp [hge]), sum_map_diff, envRightPos_zero,
            envRightPos_ge_maxLen Y le_rfl, envRightPos_ge_maxLen Y hge]
        ring
    rw [hpos] at ht ⊢
    rcases envRightPos_eq_zero_or_exists Y t with h0 | ⟨i, hi⟩
    · exact absurd h0 ht
    · rw [hi] at ht ⊢
      exact (Y i).parity_away t ht
  ends_at_zero := by
    rw [sum_map_diff, envRightPos_zero, envRightPos_ge_maxLen Y le_rfl]
    ring

private lemma posAt_envLeft {N : ℕ} (Y : StrategyN N) (t : ℕ) :
    posAt (envLeft Y) t = envLeftPos Y t := by
  simp only [posAt, envLeft, posOfSteps]
  by_cases hle : t ≤ maxLenN Y
  · rw [← List.map_take, take_range_eq (maxLenN Y) t hle, sum_map_diff, envLeftPos_zero]; ring
  · have hge : maxLenN Y ≤ t := Nat.le_of_not_le hle
    rw [List.take_of_length_le (by simp [hge]), sum_map_diff, envLeftPos_zero,
        envLeftPos_ge_maxLen Y le_rfl, envLeftPos_ge_maxLen Y hge]; ring

private lemma posAt_envRight {N : ℕ} (Y : StrategyN N) (t : ℕ) :
    posAt (envRight Y) t = envRightPos Y t := by
  simp only [posAt, envRight, posOfSteps]
  by_cases hle : t ≤ maxLenN Y
  · rw [← List.map_take, take_range_eq (maxLenN Y) t hle, sum_map_diff, envRightPos_zero]; ring
  · have hge : maxLenN Y ≤ t := Nat.le_of_not_le hle
    rw [List.take_of_length_le (by simp [hge]), sum_map_diff, envRightPos_zero,
        envRightPos_ge_maxLen Y le_rfl, envRightPos_ge_maxLen Y hge]; ring

/-- Embed a separated-ray 2-agent pair `(L, R)` into an `N`-agent profile (`N ≥ 2`):
    Agent 0 runs `L`, Agent 1 runs `R`, and Agents `2, ..., N-1` stay at `0`. -/
def embedTwo (N : ℕ) (L R : ParityTraj) : StrategyN N :=
  fun i =>
    if i.val = 0 then L
    else if i.val = 1 then R
    else idleTraj

/-- Key Parity Lemma: if `t₀ + |x|` is even, then `agentCompletion w x t₀` is ALWAYS even. -/
lemma agentCompletion_even (w : ParityTraj) (x : ℤ) (t₀ : ℕ)
    (heven : (t₀ + x.natAbs) % 2 = 0) :
    agentCompletion w x t₀ % 2 = 0 := by
  rcases agentCompletion_exists_witness w x t₀ with ⟨t, ht₀, hcone, hEq⟩
  rw [← hEq]
  simp only [returnCostAt]
  by_cases hpos : posAt w t = 0
  · rw [hpos, Int.natAbs_zero, add_zero]
    by_contra hodd
    have hgt : t₀ + x.natAbs < t := by
      rw [hpos, zero_sub, abs_neg, Int.abs_eq_natAbs] at hcone; omega
    have ht1 : 1 ≤ t := by omega
    by_cases hprev : posAt w (t - 1) = 0
    · have hcone' : |posAt w (t - 1) - x| ≤ ((t - 1 : ℕ) : ℤ) - (t₀ : ℤ) := by
        rw [hprev, zero_sub, abs_neg, Int.abs_eq_natAbs]; omega
      have hle := agentCompletion_le_of_intercept w x t₀ (t - 1) (by omega) hcone'
      rw [← hEq] at hle
      simp only [returnCostAt, hpos, hprev, Int.natAbs_zero, add_zero] at hle
      omega
    · have hstep := posAt_step_bound w (t - 1)
      have hts : t - 1 + 1 = t := Nat.sub_add_cancel ht1
      rw [hts, hpos, zero_sub, abs_neg, Int.abs_eq_natAbs] at hstep
      have habs1 : (posAt w (t - 1)).natAbs = 1 := by omega
      have hpar : posAt w (t - 1) % 2 = ((t - 1 : ℕ) : ℤ) % 2 := w.parity_away (t - 1) hprev
      omega
  · have hpar : posAt w t % 2 = (t : ℤ) % 2 := w.parity_away t hpos
    omega

/-- Coverage preservation: if `Y` covers `x`, then `embedTwo N (envLeft Y) (envRight Y)`
    covers `x` at some time `t ≤ firstVisitN Y x`. -/
lemma envelope_covers_cell {N : ℕ} (hN : 2 ≤ N) (Y : StrategyN N) (x : ℤ)
    (hcov : coversCellN Y x) :
    coversCellN (embedTwo N (envLeft Y) (envRight Y)) x ∧
    firstVisitN (embedTwo N (envLeft Y) (envRight Y)) x ≤ firstVisitN Y x := by
  rcases firstVisitN_spec Y x hcov with ⟨ht₀_le, ⟨i₀, hi₀⟩, _⟩
  let t₀ := firstVisitN Y x
  let E := embedTwo N (envLeft Y) (envRight Y)
  have hmaxE : maxLenN E = maxLenN Y := by
    apply le_antisymm
    · -- Every agent in E has length ≤ maxLenN Y
      have hlen : ∀ j : Fin N, (E j).steps.length ≤ maxLenN Y := by
        intro j
        simp only [E, embedTwo]
        split_ifs
        · simp [envLeft]
        · simp [envRight]
        · simp [idleTraj]
      have hgen : ∀ (l : List (Fin N)) (acc : ℕ), acc ≤ maxLenN Y →
          l.foldl (fun a k => max a (E k).steps.length) acc ≤ maxLenN Y := by
        intro l
        induction l with
        | nil => intro acc ha; exact ha
        | cons hd tl ih => intro acc ha; exact ih _ (max_le ha (hlen hd))
      exact hgen (List.finRange N) 0 (Nat.zero_le _)
    · have h0 : (E ⟨0, by omega⟩).steps.length ≤ maxLenN E := le_maxLenN E ⟨0, by omega⟩
      simp [E, embedTwo, envLeft] at h0
      exact h0
  -- Find an agent in E visiting `x` at some `s ≤ t₀`
  have hex : ∃ (j : Fin N) (s : ℕ), s ≤ t₀ ∧ posAt (E j) s = x := by
    by_cases hx : 0 ≤ x
    · have hR : x ≤ posAt (envRight Y) t₀ := by
        rw [posAt_envRight, ← hi₀]; exact agent_le_envRightPos Y t₀ i₀
      have h0 : posAt (envRight Y) 0 ≤ x := by rw [posAt_zero]; exact hx
      rcases discrete_IVT_up (envRight Y) x t₀ h0 hR with ⟨s, hs, hxs⟩
      refine ⟨⟨1, by omega⟩, s, hs, ?_⟩
      simp [E, embedTwo, hxs]
    · have hL : posAt (envLeft Y) t₀ ≤ x := by
        rw [posAt_envLeft, ← hi₀]; exact envLeftPos_le_agent Y t₀ i₀
      have h0 : x ≤ posAt (envLeft Y) 0 := by rw [posAt_zero]; omega
      rcases discrete_IVT_down (envLeft Y) x t₀ h0 hL with ⟨s, hs, hxs⟩
      refine ⟨⟨0, by omega⟩, s, hs, ?_⟩
      simp [E, embedTwo, hxs]
  rcases hex with ⟨j, s, hs, hxs⟩
  have hcovE : coversCellN E x := ⟨j, s, by rw [hmaxE]; exact le_trans hs ht₀_le, hxs⟩
  have hfvE := (firstVisitN_spec E x hcovE).2.2 s j hxs
  exact ⟨hcovE, le_trans hfvE hs⟩

/-- **Pointwise Dominance Theorem**: for every `N ≥ 2`, every `Y : StrategyN N`, and every
    cell `x` covered by `Y`, the clamped 2-agent envelope finishes cell `x` no later than `Y`. -/
theorem envelope_completion_le {N : ℕ} (hN : 2 ≤ N) (Y : StrategyN N) (x : ℤ)
    (hcov : coversCellN Y x) :
    completionTimeN (embedTwo N (envLeft Y) (envRight Y)) x ≤ completionTimeN Y x := by
  let E := embedTwo N (envLeft Y) (envRight Y)
  let t₀ := firstVisitN Y x
  let tE := firstVisitN E x
  let Tstar := completionTimeN Y x
  rcases envelope_covers_cell hN Y x hcov with ⟨hcovE, htE_le⟩
  have htE_le' : tE ≤ t₀ := htE_le
  rcases firstVisitN_spec Y x hcov with ⟨_, ⟨i₀, hi₀⟩, _⟩
  apply completionTimeN_le E x Tstar
  intro j
  -- Handle `x = 0` directly: `tE = 0` and every agent is at `0` at `t = 0`.
  by_cases hx0 : x = 0
  · subst hx0
    have htE0 : firstVisitN E 0 = 0 := by
      have hle := (firstVisitN_spec E 0 hcovE).2.2 0 ⟨0, by omega⟩ (posAt_zero _)
      omega
    have h0 : agentCompletion (E j) 0 (firstVisitN E 0) ≤ returnCostAt (E j) 0 := by
      apply agentCompletion_le_of_intercept
      · omega
      · rw [posAt_zero]; simp [htE0]
    have hrc0 : returnCostAt (E j) 0 = 0 := by simp [returnCostAt, posAt_zero]
    omega
  -- Now `x ≠ 0`. First establish `t₀ + |x| ≤ Tstar` and parity `(Tstar + t₀ + |x|) % 2 = 0`.
  have hpar_t0 : (t₀ + x.natAbs) % 2 = 0 := by
    have hne : posAt (Y i₀) (firstVisitN Y x) ≠ 0 := by
      rw [hi₀]; exact hx0
    have hp : posAt (Y i₀) (firstVisitN Y x) % 2 = (firstVisitN Y x : ℤ) % 2 :=
      (Y i₀).parity_away (firstVisitN Y x) hne
    rw [hi₀] at hp
    show (firstVisitN Y x + x.natAbs) % 2 = 0
    omega
  have hTstar_ge : t₀ + x.natAbs ≤ Tstar := by
    rcases agentCompletion_exists_witness (Y i₀) x t₀ with ⟨t, ht₀, hcone, hEq⟩
    have hle : agentCompletion (Y i₀) x t₀ ≤ Tstar := agentCompletion_le_completionTimeN Y x i₀
    have htri : |x| - |posAt (Y i₀) t| ≤ |posAt (Y i₀) t - x| := by
      have := abs_sub_abs_le_abs_sub x (posAt (Y i₀) t)
      rw [abs_sub_comm] at this
      exact this
    simp only [Int.abs_eq_natAbs] at htri hcone
    simp only [returnCostAt] at hEq
    omega
  have hTstar_even : Tstar % 2 = 0 := by
    -- `Tstar` is the max over `j` of `agentCompletion (Y j) x t₀`, each of which is even (or `0`).
    have hgen : ∀ (l : List (Fin N)) (acc : ℕ), acc % 2 = 0 →
        (l.foldl (fun a k => max a (agentCompletion (Y k) x t₀)) acc) % 2 = 0 := by
      intro l
      induction l with
      | nil => intro acc ha; exact ha
      | cons hd tl ih =>
        intro acc ha
        simp only [List.foldl_cons]
        apply ih
        have hhd := agentCompletion_even (Y hd) x t₀ hpar_t0
        rcases le_total acc (agentCompletion (Y hd) x t₀) with hle | hle
        · rw [max_eq_right hle]; exact hhd
        · rw [max_eq_left hle]; exact ha
    exact hgen (List.finRange N) 0 rfl
  -- Now split on which agent `j` in `E`: `j.val = 0` (`envLeft`), `j.val = 1` (`envRight`), or `idle`.
  simp only [E, embedTwo]
  split_ifs with hj0 hj1
  · -- Agent 0: `envLeft Y` (position `≤ 0`)
    by_cases hx_pos : 0 ≤ x
    · -- Opposite ray (`x > 0`, `L ≤ 0`): **Midpoint Interception Lemma**!
      let tm : ℕ := (Tstar + t₀ + x.natAbs) / 2
      have h2tm : 2 * tm = Tstar + t₀ + x.natAbs := by omega
      have htm_ge : t₀ ≤ tm := by omega
      have hL_ge : (t₀ : ℤ) + x - (tm : ℤ) ≤ posAt (envLeft Y) tm := by
        rw [posAt_envLeft]
        apply le_envLeftPos
        · omega
        · intro k
          rcases agentCompletion_exists_witness (Y k) x t₀ with ⟨tk, htk_ge, htk_cone, htk_eq⟩
          have htk_le : returnCostAt (Y k) tk ≤ Tstar := by
            rw [htk_eq]; exact agentCompletion_le_completionTimeN Y x k
          simp only [returnCostAt] at htk_le
          rcases le_total tk tm with hle | hle
          · -- `tk ≤ tm`: `posAt (Y k) tm ≥ posAt (Y k) tk - (tm - tk)` and `posAt (Y k) tk ≥ x - (tk - t₀)`
            have hlip := posAt_lipschitz_le (Y k) hle
            have h1 : x - ((tk : ℤ) - (t₀ : ℤ)) ≤ posAt (Y k) tk := by
              have := (abs_le.mp htk_cone).1; omega
            have h2 : posAt (Y k) tk - ((tm : ℤ) - (tk : ℤ)) ≤ posAt (Y k) tm := by
              have := (abs_le.mp hlip).1; omega
            omega
          · -- `tm ≤ tk`: `posAt (Y k) tm ≥ posAt (Y k) tk - (tk - tm)` and `tk - posAt (Y k) tk ≤ Tstar`
            have hlip := posAt_lipschitz_le (Y k) hle
            have h1 : (tk : ℤ) - posAt (Y k) tk ≤ (Tstar : ℤ) := by omega
            have h2 : posAt (Y k) tk - ((tk : ℤ) - (tm : ℤ)) ≤ posAt (Y k) tm := by
              have := (abs_le.mp hlip).2; omega
            omega
      have hL_nonpos : posAt (envLeft Y) tm ≤ 0 := by
        rw [posAt_envLeft]; exact envLeftPos_nonpos Y tm
      have hcone : |posAt (envLeft Y) tm - x| ≤ (tm : ℤ) - (tE : ℤ) :=
        abs_le.mpr ⟨by omega, by omega⟩
      have hle := agentCompletion_le_of_intercept (envLeft Y) x tE tm (le_trans htE_le' htm_ge) hcone
      have hcost : returnCostAt (envLeft Y) tm ≤ Tstar := by
        simp only [returnCostAt]; omega
      exact le_trans hle hcost
    · -- Same ray (`x < 0`, `L ≤ 0`): `envLeft Y` is already at `x` at time `tE`!
      have hvisit : posAt (envLeft Y) tE = x := by
        rcases firstVisitN_spec E x hcovE with ⟨_, ⟨k, hk⟩, _⟩
        simp only [E, embedTwo] at hk
        split_ifs at hk with hk0 hk1
        · exact hk
        · have hk' : posAt (envRight Y) tE = x := hk
          have hnn : 0 ≤ posAt (envRight Y) tE := by rw [posAt_envRight]; exact envRightPos_nonneg Y tE
          omega
        · rw [posAt_idle] at hk; exact absurd hk.symm hx0
      have hle := agentCompletion_le_of_intercept (envLeft Y) x tE tE le_rfl (by rw [hvisit]; simp)
      have hcost : returnCostAt (envLeft Y) tE ≤ Tstar := by
        simp only [returnCostAt, hvisit]; omega
      exact le_trans hle hcost
  · -- Agent 1: `envRight Y` (position `≥ 0`) — symmetric!
    by_cases hx_neg : x ≤ 0
    · -- Opposite ray (`x < 0`, `R ≥ 0`): **Midpoint Interception Lemma**!
      let tm : ℕ := (Tstar + t₀ + x.natAbs) / 2
      have h2tm : 2 * tm = Tstar + t₀ + x.natAbs := by omega
      have htm_ge : t₀ ≤ tm := by omega
      have hR_le : posAt (envRight Y) tm ≤ (tm : ℤ) - (t₀ : ℤ) + x := by
        rw [posAt_envRight]
        apply envRightPos_le
        · omega
        · intro k
          rcases agentCompletion_exists_witness (Y k) x t₀ with ⟨tk, htk_ge, htk_cone, htk_eq⟩
          have htk_le : returnCostAt (Y k) tk ≤ Tstar := by
            rw [htk_eq]; exact agentCompletion_le_completionTimeN Y x k
          simp only [returnCostAt] at htk_le
          rcases le_total tk tm with hle | hle
          · have hlip := posAt_lipschitz_le (Y k) hle
            have h1 : posAt (Y k) tk ≤ x + ((tk : ℤ) - (t₀ : ℤ)) := by
              have := (abs_le.mp htk_cone).2; omega
            have h2 : posAt (Y k) tm ≤ posAt (Y k) tk + ((tm : ℤ) - (tk : ℤ)) := by
              have := (abs_le.mp hlip).2; omega
            omega
          · have hlip := posAt_lipschitz_le (Y k) hle
            have h1 : (tk : ℤ) + posAt (Y k) tk ≤ (Tstar : ℤ) := by omega
            have h2 : posAt (Y k) tm ≤ posAt (Y k) tk + ((tk : ℤ) - (tm : ℤ)) := by
              have := (abs_le.mp hlip).1; omega
            omega
      have hR_nonneg : 0 ≤ posAt (envRight Y) tm := by
        rw [posAt_envRight]; exact envRightPos_nonneg Y tm
      have hcone : |posAt (envRight Y) tm - x| ≤ (tm : ℤ) - (tE : ℤ) :=
        abs_le.mpr ⟨by omega, by omega⟩
      have hle := agentCompletion_le_of_intercept (envRight Y) x tE tm (le_trans htE_le' htm_ge) hcone
      have hcost : returnCostAt (envRight Y) tm ≤ Tstar := by
        simp only [returnCostAt]; omega
      exact le_trans hle hcost
    · -- Same ray (`x > 0`, `R ≥ 0`): `envRight Y` is already at `x` at time `tE`!
      have hvisit : posAt (envRight Y) tE = x := by
        rcases firstVisitN_spec E x hcovE with ⟨_, ⟨k, hk⟩, _⟩
        simp only [E, embedTwo] at hk
        split_ifs at hk with hk0 hk1
        · have hk' : posAt (envLeft Y) tE = x := hk
          have hnp : posAt (envLeft Y) tE ≤ 0 := by rw [posAt_envLeft]; exact envLeftPos_nonpos Y tE
          omega
        · exact hk
        · rw [posAt_idle] at hk; exact absurd hk.symm hx0
      have hle := agentCompletion_le_of_intercept (envRight Y) x tE tE le_rfl (by rw [hvisit]; simp)
      have hcost : returnCostAt (envRight Y) tE ≤ Tstar := by
        simp only [returnCostAt, hvisit]; omega
      exact le_trans hle hcost
  · -- Agents `2, ..., N-1`: `idleTraj` (always at `0`, met when finder returns at `tE + |x|`).
    have hle := agentCompletion_le_of_intercept idleTraj x tE (tE + x.natAbs) (Nat.le_add_right _ _) (by
      rw [posAt_idle]; simp only [zero_sub, abs_neg, Int.abs_eq_natAbs]; omega)
    have hcost : returnCostAt idleTraj (tE + x.natAbs) ≤ Tstar := by
      simp only [returnCostAt, posAt_idle, Int.natAbs_zero, add_zero]
      omega
    exact le_trans hle hcost

/-- **Grand Theorem A (Exact N-to-2 Envelope Reduction)**:
    For every `N ≥ 2`, every finite discrete distribution `D`, and every covering `N`-person
    strategy `Y`, the clamped 2-agent separated-ray envelope covers `D` and achieves
    expected return time `≤ expectedReturnTimeN D Y`. -/
theorem envelope_dominates_N_agents {bounds : ℤ × ℤ} {N : ℕ} (hN : 2 ≤ N)
    (D : DiscreteDist bounds) (Y : StrategyN N) (hcov : CoversDistN D Y) :
    CoversDistN D (embedTwo N (envLeft Y) (envRight Y)) ∧
    expectedReturnTimeN D (embedTwo N (envLeft Y) (envRight Y)) ≤ expectedReturnTimeN D Y := by
  let E := embedTwo N (envLeft Y) (envRight Y)
  refine ⟨fun x hx => (envelope_covers_cell hN Y x (hcov x hx)).1, ?_⟩
  have hlist : ∀ l : List ℤ,
      (∀ x ∈ l, x ∈ Int.range bounds.1 (bounds.2 + 1)) →
      (l.map (fun x => D.prob x * (completionTimeN E x : ℚ))).sum ≤
      (l.map (fun x => D.prob x * (completionTimeN Y x : ℚ))).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons]
      have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      have hx_term : D.prob x * (completionTimeN E x : ℚ) ≤
          D.prob x * (completionTimeN Y x : ℚ) := by
        by_cases hp : D.prob x = 0
        · simp [hp]
        · have hx_mem : x ∈ supportList D := by
            rw [supportList, List.mem_filter]
            exact ⟨hl x List.mem_cons_self, by simp [hp]⟩
          have hle : completionTimeN E x ≤ completionTimeN Y x :=
            envelope_completion_le hN Y x (hcov x hx_mem)
          have hleQ : (completionTimeN E x : ℚ) ≤ (completionTimeN Y x : ℚ) := by
            exact_mod_cast hle
          exact mul_le_mul_of_nonneg_left hleQ (D.nonneg x)
      linarith
  exact hlist (Int.range bounds.1 (bounds.2 + 1)) (fun _ h => h)

end FindingRandomParticle.NPeople
