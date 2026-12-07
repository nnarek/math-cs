module

public import MathCS.FindingRandomParticle.DiscreteFinite.NPeople.NToTwoReduction
import all MathCS.FindingRandomParticle.DiscreteFinite.NPeople.NToTwoReduction
import all MathCS.FindingRandomParticle.DiscreteFinite.NPeople.ProblemStatement

@[expose] public section

/-!
# Grand Theorem B: Finite-Horizon Reduction & Provably Globally Optimal N-Person Algorithm

Combining **Grand Theorem A** (`envelope_dominates_N_agents`) with a **Finite-Horizon
Truncation Theorem**, we construct a computable algorithm `solveOptimalNPeople` for **any**
`N ≥ 1` and **any** finite discrete distribution `D : DiscreteDist bounds`, and formally prove
(with zero `sorry` and zero axioms) that it achieves the **exact global minimum** expected
return time over **all** covering `N`-person `ParityTraj` profiles:

  `theorem solveOptimalNPeople_isGloballyOptimal : IsGloballyOptimalN D (solveOptimalNPeople N hN D)`

## Architecture of the Proof
1. **Baseline Upper Bound**: For `N ≥ 2`, `baselineTwo N bounds` sends Agent 0 on
   `0 → -A → 0` and Agent 1 on `0 → B → 0` (Agents `2..N-1` idle at `0`), covering `D`
   with rational expected return time `U`. (For `N = 1`, `baselineOne bounds` runs
   `0 → -A → 0 → B → 0`.)
2. **Markov / Minimum-Probability Cutoff**: Let `pMin = min_{x ∈ supportList D} D.prob x > 0`
   and `M = (U / pMin).floor.toNat`. Any covering strategy `Y` with `E[T(X | Y)] ≤ U`
   must satisfy `completionTimeN Y x ≤ M` for EVERY `x ∈ supportList D`.
3. **Horizon Truncation (`truncToZero`)**: Following `Y i` up to time `M` and then walking
   straight back to `0` preserves `ParityTraj`, preserves ray containment (`≤ 0` or `≥ 0`),
   bounds length by `≤ 2 * M`, and never increases `completionTimeN` for any cell with
   `completionTimeN Y x ≤ M`.
4. **Exact Global Minimization**:
   - For `N = 1`: minimize over all valid `ParityTraj`s of length `≤ 2 * M`.
   - For `N ≥ 2`: by Grand Theorem A, every `N`-person strategy is dominated by a separated-ray
     pair `(L, R)` embedded via `embedTwo N L R`; truncating `(L, R)` at `M` places it inside
     the finite search space `allLeftParityTrajs (2 * M) × allRightParityTrajs (2 * M)`.
5. **Fast Polynomial-Time Solver (`syncDPTableSolve`)**: For large grids (e.g., `[-5, 5]` or
   `[-25, 25]`), we also provide the `O(n_L^2 * n_R^2)` synchronized check-in DP solver
   embedded into `N` agents via `embedTwo N`.
-/

namespace FindingRandomParticle.NPeople

/-! ### 1. Horizon Truncation (`truncToZero`) -/

/-- Pad a step list to length `M` (appending `0`s if shorter) or take its first `M` steps. -/
def takePadZero (steps : List ℤ) (M : ℕ) : List ℤ :=
  steps.take M ++ List.replicate (M - steps.length) 0

private lemma takePadZero_length (steps : List ℤ) (M : ℕ) :
    (takePadZero steps M).length = M := by
  simp [takePadZero]; omega

private lemma takePadZero_posOfSteps_le (w : ParityTraj) (M t : ℕ) (ht : t ≤ M) :
    posOfSteps (takePadZero w.steps M) t = posAt w t := by
  simp only [posOfSteps, takePadZero, posAt]
  by_cases hlen : t ≤ w.steps.length
  · rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left ht]
  · have hge : w.steps.length ≤ t := Nat.le_of_not_le hlen
    rw [List.take_append, List.sum_append, List.take_take, Nat.min_eq_left ht,
        List.take_of_length_le hge, w.ends_at_zero, List.take_replicate,
        List.sum_replicate, smul_zero, add_zero]

/-- Straight-line unit steps returning from `p` to `0` (`|p|` steps of `+1` if `p < 0`, `-1` if `p > 0`). -/
def returnSteps (p : ℤ) : List ℤ :=
  List.replicate p.natAbs (if p < 0 then 1 else -1)

private lemma returnSteps_length (p : ℤ) : (returnSteps p).length = p.natAbs := by
  simp [returnSteps]

private lemma returnSteps_sum (p : ℤ) : (returnSteps p).sum = -p := by
  simp only [returnSteps, List.sum_replicate, nsmul_eq_mul]
  split_ifs with h <;> omega

/-- Truncate a `ParityTraj` at time `M` and walk straight back to `0`. -/
def truncToZero (w : ParityTraj) (M : ℕ) : ParityTraj where
  steps := takePadZero w.steps M ++ returnSteps (posAt w M)
  step_valid := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_append.mp h1 with ha | hb
      · exact w.step_valid s (List.mem_of_mem_take ha)
      · rw [List.mem_replicate] at hb; exact Or.inr (Or.inl hb.2)
    · rw [returnSteps, List.mem_replicate] at h2
      split_ifs at h2 <;> simp [h2.2]
  parity_away := by
    intro t ht
    by_cases hle : t ≤ M
    · have hpos : posOfSteps (takePadZero w.steps M ++ returnSteps (posAt w M)) t = posAt w t := by
        simp only [posOfSteps]
        rw [List.take_append_of_le_length (by rw [takePadZero_length]; exact hle)]
        exact takePadZero_posOfSteps_le w M t hle
      rw [hpos] at ht ⊢
      exact w.parity_away t ht
    · have hgt : M < t := Nat.lt_of_not_le hle
      let p := posAt w M
      have hpos : posOfSteps (takePadZero w.steps M ++ returnSteps p) t =
          p + ((min (t - M) p.natAbs : ℕ) : ℤ) * (if p < 0 then 1 else -1) := by
        simp only [posOfSteps]
        rw [List.take_append, List.sum_append, takePadZero_length,
            List.take_of_length_le (by rw [takePadZero_length]; omega)]
        have hM : (takePadZero w.steps M).sum = p := by
          have := takePadZero_posOfSteps_le w M M le_rfl
          simp only [posOfSteps, List.take_of_length_le (le_of_eq (takePadZero_length w.steps M))] at this
          exact this
        rw [hM, returnSteps, List.take_replicate, List.sum_replicate, nsmul_eq_mul]
      rw [hpos] at ht ⊢
      have hp_ne : p ≠ 0 := by
        intro hp0
        rw [hp0] at ht
        simp at ht
      have hlt_abs : t - M < p.natAbs := by
        by_contra hge
        have hmin : min (t - M) p.natAbs = p.natAbs := Nat.min_eq_right (Nat.le_of_not_lt hge)
        rw [hmin] at ht
        split_ifs at ht <;> omega
      rw [Nat.min_eq_left (le_of_lt hlt_abs)] at ht ⊢
      have hparM : p % 2 = (M : ℤ) % 2 := w.parity_away M hp_ne
      split_ifs <;> omega
  ends_at_zero := by
    rw [List.sum_append]
    have hM : (takePadZero w.steps M).sum = posAt w M := by
      have := takePadZero_posOfSteps_le w M M le_rfl
      simp only [posOfSteps, List.take_of_length_le (le_of_eq (takePadZero_length w.steps M))] at this
      exact this
    rw [hM, returnSteps_sum]
    ring

private lemma truncToZero_length_le (w : ParityTraj) (M : ℕ) :
    (truncToZero w M).steps.length ≤ 2 * M := by
  simp only [truncToZero, List.length_append, takePadZero_length, returnSteps_length]
  have habs := posAt_abs_le w M
  rw [Int.abs_eq_natAbs] at habs
  omega

private lemma posAt_truncToZero_le (w : ParityTraj) (M t : ℕ) (ht : t ≤ M) :
    posAt (truncToZero w M) t = posAt w t := by
  simp only [posAt, truncToZero, posOfSteps]
  rw [List.take_append_of_le_length (by rw [takePadZero_length]; exact ht)]
  exact takePadZero_posOfSteps_le w M t ht

private lemma truncToZero_nonpos (w : ParityTraj) (M : ℕ) (hw : ∀ t, posAt w t ≤ 0) :
    ∀ t, posAt (truncToZero w M) t ≤ 0 := by
  intro t
  by_cases hle : t ≤ M
  · rw [posAt_truncToZero_le w M t hle]; exact hw t
  · show posOfSteps (truncToZero w M).steps t ≤ 0
    simp only [truncToZero, posOfSteps]
    rw [List.take_append, List.sum_append, takePadZero_length,
        List.take_of_length_le (by rw [takePadZero_length]; omega)]
    have hM : (takePadZero w.steps M).sum = posAt w M := by
      have := takePadZero_posOfSteps_le w M M le_rfl
      simp only [posOfSteps, List.take_of_length_le (le_of_eq (takePadZero_length w.steps M))] at this
      exact this
    rw [hM, returnSteps, List.take_replicate, List.sum_replicate, nsmul_eq_mul]
    have hp := hw M
    have hmin : min (t - M) (posAt w M).natAbs ≤ (posAt w M).natAbs := Nat.min_le_right _ _
    split_ifs <;> omega

private lemma truncToZero_nonneg (w : ParityTraj) (M : ℕ) (hw : ∀ t, 0 ≤ posAt w t) :
    ∀ t, 0 ≤ posAt (truncToZero w M) t := by
  intro t
  by_cases hle : t ≤ M
  · rw [posAt_truncToZero_le w M t hle]; exact hw t
  · show 0 ≤ posOfSteps (truncToZero w M).steps t
    simp only [truncToZero, posOfSteps]
    rw [List.take_append, List.sum_append, takePadZero_length,
        List.take_of_length_le (by rw [takePadZero_length]; omega)]
    have hM : (takePadZero w.steps M).sum = posAt w M := by
      have := takePadZero_posOfSteps_le w M M le_rfl
      simp only [posOfSteps, List.take_of_length_le (le_of_eq (takePadZero_length w.steps M))] at this
      exact this
    rw [hM, returnSteps, List.take_replicate, List.sum_replicate, nsmul_eq_mul]
    have hp := hw M
    have hmin : min (t - M) (posAt w M).natAbs ≤ (posAt w M).natAbs := Nat.min_le_right _ _
    split_ifs <;> omega

/-- Truncating every agent in `Y` at `M` preserves coverage and never increases `completionTimeN`
    for any cell `x` with `completionTimeN Y x ≤ M`. -/
lemma truncStrategy_completion_le {N : ℕ} (hN : 0 < N) (Y : StrategyN N) (M : ℕ) (x : ℤ)
    (hcov : coversCellN Y x) (hM : completionTimeN Y x ≤ M) :
    let Y' : StrategyN N := fun i => truncToZero (Y i) M
    coversCellN Y' x ∧ completionTimeN Y' x ≤ completionTimeN Y x := by
  intro Y'
  rcases firstVisitN_spec Y x hcov with ⟨_, ⟨i₀, hi₀⟩, hmin⟩
  let t₀ := firstVisitN Y x
  have ht0_le_M : t₀ ≤ M := by
    have h1 : agentCompletion (Y i₀) x t₀ ≤ completionTimeN Y x :=
      agentCompletion_le_completionTimeN Y x i₀
    rcases agentCompletion_exists_witness (Y i₀) x t₀ with ⟨t, ht_ge, _, hEq⟩
    simp only [returnCostAt] at hEq
    omega
  have hmaxY' : M ≤ maxLenN Y' := by
    have h0 := le_maxLenN Y' ⟨0, hN⟩
    have hlen : M ≤ (Y' ⟨0, hN⟩).steps.length := by
      simp only [Y', truncToZero, List.length_append, takePadZero_length]
      omega
    exact le_trans hlen h0
  have hpos_i0 : posAt (Y' i₀) t₀ = x := by
    rw [posAt_truncToZero_le (Y i₀) M t₀ ht0_le_M]; exact hi₀
  have hcov' : coversCellN Y' x := ⟨i₀, t₀, le_trans ht0_le_M hmaxY', hpos_i0⟩
  have hfv_le : firstVisitN Y' x ≤ t₀ := (firstVisitN_spec Y' x hcov').2.2 t₀ i₀ hpos_i0
  refine ⟨hcov', ?_⟩
  apply completionTimeN_le Y' x (completionTimeN Y x)
  intro j
  rcases agentCompletion_exists_witness (Y j) x t₀ with ⟨tj, htj_ge, htj_cone, htj_eq⟩
  have htj_cost : returnCostAt (Y j) tj ≤ completionTimeN Y x := by
    rw [htj_eq]; exact agentCompletion_le_completionTimeN Y x j
  have htj_le_M : tj ≤ M := by simp only [returnCostAt] at htj_cost; omega
  have hpos_j : posAt (Y' j) tj = posAt (Y j) tj :=
    posAt_truncToZero_le (Y j) M tj htj_le_M
  have hcone' : |posAt (Y' j) tj - x| ≤ (tj : ℤ) - (firstVisitN Y' x : ℤ) := by
    rw [hpos_j]; omega
  have hle := agentCompletion_le_of_intercept (Y' j) x (firstVisitN Y' x) tj
    (le_trans hfv_le htj_ge) hcone'
  have hrc : returnCostAt (Y' j) tj = returnCostAt (Y j) tj := by
    simp only [returnCostAt, hpos_j]
  rw [hrc] at hle
  exact le_trans hle htj_cost

/-! ### 2. Simple Covering Baselines & Explicit Horizon Bound -/

/-- Out-and-back excursion `0 → dir * d → 0` of length `2 * d` (`dir = -1` or `1`). -/
def rayTrip (d : ℕ) (dir : ℤ) (hdir : dir = -1 ∨ dir = 1) : ParityTraj where
  steps := List.replicate d dir ++ List.replicate d (-dir)
  step_valid := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · rw [List.mem_replicate] at h1; rcases hdir with rfl | rfl <;> simp [h1.2]
    · rw [List.mem_replicate] at h2; rcases hdir with rfl | rfl <;> simp [h2.2]
  parity_away := by
    intro t ht
    simp only [posOfSteps] at ht ⊢
    by_cases h1 : t ≤ d
    · rw [List.take_append_of_le_length (by simp [h1]), List.take_replicate,
          Nat.min_eq_left h1, List.sum_replicate, nsmul_eq_mul]
      rcases hdir with rfl | rfl <;> omega
    · by_cases h2 : t ≤ 2 * d
      · rw [List.take_append, List.sum_append, List.length_replicate,
            List.take_of_length_le (by simp; omega), List.take_replicate,
            Nat.min_eq_left (by omega : t - d ≤ d), List.sum_replicate,
            List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul]
        rcases hdir with rfl | rfl <;> omega
      · rw [List.take_of_length_le (by simp; omega), List.sum_append,
            List.sum_replicate, List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul] at ht
        rcases hdir with rfl | rfl <;> omega
  ends_at_zero := by
    rw [List.sum_append, List.sum_replicate, List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul]
    ring

private lemma posAt_rayTrip_out (d : ℕ) (dir : ℤ) (hdir : dir = -1 ∨ dir = 1) (t : ℕ) (ht : t ≤ d) :
    posAt (rayTrip d dir hdir) t = (t : ℤ) * dir := by
  simp only [posAt, rayTrip, posOfSteps]
  rw [List.take_append_of_le_length (by simp [ht]), List.take_replicate,
      Nat.min_eq_left ht, List.sum_replicate, nsmul_eq_mul]

/-- Baseline 2-agent (embedded in `N ≥ 2`) separated-ray strategy covering `[bounds.1, bounds.2]`. -/
def baselineTwo (N : ℕ) (bounds : ℤ × ℤ) : StrategyN N :=
  embedTwo N
    (rayTrip (-bounds.1).toNat (-1) (Or.inl rfl))
    (rayTrip bounds.2.toNat 1 (Or.inr rfl))

private lemma rayTrip_length (d : ℕ) (dir : ℤ) (hdir : dir = -1 ∨ dir = 1) :
    (rayTrip d dir hdir).steps.length = 2 * d := by
  simp only [rayTrip, List.length_append, List.length_replicate]
  omega

private lemma baselineTwo_one (N : ℕ) (bounds : ℤ × ℤ) (h : 1 < N) :
    baselineTwo N bounds ⟨1, h⟩ = rayTrip bounds.2.toNat 1 (Or.inr rfl) := rfl

private lemma baselineTwo_zero (N : ℕ) (bounds : ℤ × ℤ) (h : 0 < N) :
    baselineTwo N bounds ⟨0, h⟩ = rayTrip (-bounds.1).toNat (-1) (Or.inl rfl) := rfl

/-- Concatenation of two `ParityTraj`s (assuming the first has even length, which holds for `rayTrip`). -/
def concatEven (w₁ w₂ : ParityTraj) (heven : w₁.steps.length % 2 = 0) : ParityTraj where
  steps := w₁.steps ++ w₂.steps
  step_valid := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact w₁.step_valid s h1
    · exact w₂.step_valid s h2
  parity_away := by
    intro t ht
    simp only [posOfSteps] at ht ⊢
    by_cases h1 : t ≤ w₁.steps.length
    · rw [List.take_append_of_le_length h1] at ht ⊢
      exact w₁.parity_away t ht
    · rw [List.take_append, List.sum_append, List.take_of_length_le (Nat.le_of_not_le h1),
          w₁.ends_at_zero, zero_add] at ht ⊢
      have hp := w₂.parity_away (t - w₁.steps.length) ht
      simp only [posOfSteps] at hp
      omega
  ends_at_zero := by
    rw [List.sum_append, w₁.ends_at_zero, w₂.ends_at_zero, add_zero]

/-- Baseline 1-person strategy covering `[bounds.1, bounds.2]`: `0 → -A → 0 → B → 0`. -/
def baselineOne (bounds : ℤ × ℤ) : StrategyN 1 :=
  fun _ =>
    concatEven
      (rayTrip (-bounds.1).toNat (-1) (Or.inl rfl))
      (rayTrip bounds.2.toNat 1 (Or.inr rfl))
      (by simp [rayTrip]; omega)

private lemma baselineTwo_covers {bounds : ℤ × ℤ} {N : ℕ} (hN : 2 ≤ N) (D : DiscreteDist bounds) :
    CoversDistN D (baselineTwo N bounds) := by
  intro x hx
  have hxb := (mem_supportList_iff D x).mp hx
  by_cases hx0 : 0 ≤ x
  · let k := x.natAbs
    have hk : k ≤ bounds.2.toNat := by omega
    have hpos : posAt (baselineTwo N bounds ⟨1, by omega⟩) k = x := by
      rw [baselineTwo_one N bounds (by omega), posAt_rayTrip_out bounds.2.toNat 1 (Or.inr rfl) k hk]
      omega
    have hlen : k ≤ maxLenN (baselineTwo N bounds) := by
      have h1 := le_maxLenN (baselineTwo N bounds) ⟨1, by omega⟩
      rw [baselineTwo_one N bounds (by omega), rayTrip_length] at h1
      omega
    exact ⟨⟨1, by omega⟩, k, hlen, hpos⟩
  · let k := x.natAbs
    have hk : k ≤ (-bounds.1).toNat := by omega
    have hpos : posAt (baselineTwo N bounds ⟨0, by omega⟩) k = x := by
      rw [baselineTwo_zero N bounds (by omega), posAt_rayTrip_out (-bounds.1).toNat (-1) (Or.inl rfl) k hk]
      omega
    have hlen : k ≤ maxLenN (baselineTwo N bounds) := by
      have h0 := le_maxLenN (baselineTwo N bounds) ⟨0, by omega⟩
      rw [baselineTwo_zero N bounds (by omega), rayTrip_length] at h0
      omega
    exact ⟨⟨0, by omega⟩, k, hlen, hpos⟩

private lemma baselineOne_covers {bounds : ℤ × ℤ} (D : DiscreteDist bounds) :
    CoversDistN D (baselineOne bounds) := by
  intro x hx
  have hxb := (mem_supportList_iff D x).mp hx
  let A := (-bounds.1).toNat
  let B := bounds.2.toNat
  let w₁ := rayTrip A (-1) (Or.inl rfl)
  let w₂ := rayTrip B 1 (Or.inr rfl)
  have hmax : 2 * A + 2 * B ≤ maxLenN (baselineOne bounds) := by
    have h0 := le_maxLenN (baselineOne bounds) ⟨0, by omega⟩
    simp [baselineOne, concatEven, rayTrip, A, B] at h0
    omega
  by_cases hx0 : x ≤ 0
  · let k := x.natAbs
    have hk : k ≤ A := by omega
    have hpos : posAt (baselineOne bounds ⟨0, by omega⟩) k = x := by
      simp only [baselineOne, concatEven, posAt, posOfSteps]
      rw [List.take_append_of_le_length (by simp [rayTrip]; omega)]
      have := posAt_rayTrip_out A (-1) (Or.inl rfl) k hk
      simp only [posAt, posOfSteps] at this
      rw [this]; omega
    exact ⟨⟨0, by omega⟩, k, by omega, hpos⟩
  · let k := x.natAbs
    have hk : k ≤ B := by omega
    have hpos : posAt (baselineOne bounds ⟨0, by omega⟩) (2 * A + k) = x := by
      simp only [baselineOne, concatEven, posAt, posOfSteps]
      have hlen1 : (rayTrip A (-1) (Or.inl rfl)).steps.length = 2 * A := by
        simp [rayTrip]; omega
      rw [List.take_append, List.sum_append, hlen1,
          List.take_of_length_le (by rw [hlen1]; omega),
          (rayTrip A (-1) (Or.inl rfl)).ends_at_zero, zero_add,
          Nat.add_sub_cancel_left]
      have := posAt_rayTrip_out B 1 (Or.inr rfl) k hk
      simp only [posAt, posOfSteps] at this
      rw [this]; omega
    exact ⟨⟨0, by omega⟩, 2 * A + k, by omega, hpos⟩

/-- Minimum positive probability in `supportList D`. -/
def minSupportProb {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : ℚ :=
  match supportList D with
  | [] => 1
  | x :: xs => xs.foldl (fun acc y => min acc (D.prob y)) (D.prob x)

private lemma minSupportProb_pos {bounds : ℤ × ℤ} (D : DiscreteDist bounds) :
    0 < minSupportProb D := by
  have hne := supportList_nonempty D
  unfold minSupportProb
  cases h : supportList D with
  | nil => exact absurd h hne
  | cons x xs =>
    have hx : 0 < D.prob x := prob_pos_of_mem_support D (by rw [h]; exact List.mem_cons_self)
    have hgen : ∀ (l : List ℤ) (acc : ℚ), 0 < acc → (∀ y ∈ l, 0 < D.prob y) →
        0 < l.foldl (fun a y => min a (D.prob y)) acc := by
      intro l
      induction l with
      | nil => intro acc ha _; exact ha
      | cons hd tl ih =>
        intro acc ha hl
        exact ih _ (lt_min ha (hl hd List.mem_cons_self))
          (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    exact hgen xs (D.prob x) hx (fun y hy =>
      prob_pos_of_mem_support D (by rw [h]; exact List.mem_cons_of_mem _ hy))

private lemma minSupportProb_le {bounds : ℤ × ℤ} (D : DiscreteDist bounds) {x : ℤ}
    (hx : x ∈ supportList D) : minSupportProb D ≤ D.prob x := by
  unfold minSupportProb
  cases h : supportList D with
  | nil => rw [h] at hx; exact absurd hx (List.not_mem_nil)
  | cons hd tl =>
    rw [h] at hx
    have hgen : ∀ (l : List ℤ) (acc : ℚ),
        (∀ y ∈ l, l.foldl (fun a z => min a (D.prob z)) acc ≤ D.prob y) ∧
        l.foldl (fun a z => min a (D.prob z)) acc ≤ acc := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc
        rcases ih (min acc (D.prob a)) with ⟨h1, h2⟩
        refine ⟨?_, le_trans h2 (min_le_left _ _)⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | htl
        · exact le_trans h2 (min_le_right _ _)
        · exact h1 y htl
    rcases List.mem_cons.mp hx with rfl | htl
    · exact (hgen tl (D.prob x)).2
    · exact (hgen tl (D.prob hd)).1 x htl

/-- Markov cutoff: if `E[T(X | Y)] ≤ U`, then `completionTimeN Y x ≤ ⌊U / pMin⌋` for all `x ∈ supportList D`. -/
lemma completionTimeN_le_of_expected_le {bounds : ℤ × ℤ} {N : ℕ}
    (D : DiscreteDist bounds) (Y : StrategyN N) (U : ℚ)
    (hE : expectedReturnTimeN D Y ≤ U) (x : ℤ) (hx : x ∈ supportList D) :
    completionTimeN Y x ≤ (U / minSupportProb D).floor.toNat := by
  have hx_ico : x ∈ Int.range bounds.1 (bounds.2 + 1) := (List.mem_filter.mp hx).1
  have hterm_le : D.prob x * (completionTimeN Y x : ℚ) ≤ expectedReturnTimeN D Y := by
    have hgen : ∀ (l : List ℤ), x ∈ l →
        (∀ y ∈ l, 0 ≤ D.prob y * (completionTimeN Y y : ℚ)) →
        D.prob x * (completionTimeN Y x : ℚ) ≤
          (l.map (fun y => D.prob y * (completionTimeN Y y : ℚ))).sum := by
      intro l
      induction l with
      | nil => intro h; exact absurd h (List.not_mem_nil)
      | cons hd tl ih =>
        intro hmem hnn
        simp only [List.map_cons, List.sum_cons]
        have hhd_nn := hnn hd List.mem_cons_self
        have htl_nn : 0 ≤ (tl.map (fun y => D.prob y * (completionTimeN Y y : ℚ))).sum := by
          apply List.sum_nonneg
          intro q hq
          rcases List.mem_map.mp hq with ⟨y, hy, rfl⟩
          exact hnn y (List.mem_cons_of_mem _ hy)
        rcases List.mem_cons.mp hmem with rfl | htl
        · linarith
        · have := ih htl (fun y hy => hnn y (List.mem_cons_of_mem _ hy))
          linarith
    exact hgen (Int.range bounds.1 (bounds.2 + 1)) hx_ico (fun y _ =>
      mul_nonneg (D.nonneg y) (Nat.cast_nonneg _))
  have hp_pos : 0 < minSupportProb D := minSupportProb_pos D
  have hp_le : minSupportProb D ≤ D.prob x := minSupportProb_le D hx
  have hmul : minSupportProb D * (completionTimeN Y x : ℚ) ≤ U := by
    have h1 : minSupportProb D * (completionTimeN Y x : ℚ) ≤
        D.prob x * (completionTimeN Y x : ℚ) :=
      mul_le_mul_of_nonneg_right hp_le (Nat.cast_nonneg _)
    linarith
  have hdiv : ((completionTimeN Y x : ℤ) : ℚ) ≤ U / minSupportProb D := by
    rw [le_div_iff₀ hp_pos]
    simpa [mul_comm] using hmul
  have hfl : (completionTimeN Y x : ℤ) ≤ (U / minSupportProb D).floor :=
    Int.le_floor.mpr hdiv
  omega

/-- Explicit finite horizon `M(N, D)` for exact global search. -/
def horizonCutoff {bounds : ℤ × ℤ} (N : ℕ) (D : DiscreteDist bounds) : ℕ :=
  let U := if N = 1 then expectedReturnTimeN D (baselineOne bounds)
           else expectedReturnTimeN D (baselineTwo N bounds)
  (U / minSupportProb D).floor.toNat

/-! ### 3. Complete Finite Enumerators for `ParityTraj` -/

/-- All step lists of length `≤ maxLen` with steps in `{-1, 0, 1}`. -/
def allStepLists : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 =>
    let prev := allStepLists n
    [] :: (prev.map (fun s => -1 :: s) ++ prev.map (fun s => 0 :: s) ++ prev.map (fun s => 1 :: s))

private lemma mem_allStepLists (maxLen : ℕ) (l : List ℤ)
    (hlen : l.length ≤ maxLen) (hval : ∀ s ∈ l, s = -1 ∨ s = 0 ∨ s = 1) :
    l ∈ allStepLists maxLen := by
  induction maxLen generalizing l with
  | zero =>
    cases l with
    | nil => simp [allStepLists]
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases l with
    | nil => simp [allStepLists]
    | cons hd tl =>
      have htl_len : tl.length ≤ n := by simp at hlen; omega
      have htl_mem : tl ∈ allStepLists n :=
        ih tl htl_len (fun s hs => hval s (List.mem_cons_of_mem _ hs))
      simp only [allStepLists, List.mem_cons, List.mem_append, List.mem_map]
      right
      rcases hval hd List.mem_cons_self with rfl | rfl | rfl
      · left; left; exact ⟨tl, htl_mem, rfl⟩
      · left; right; exact ⟨tl, htl_mem, rfl⟩
      · right; exact ⟨tl, htl_mem, rfl⟩

/-- Decidable check for `ParityTraj` validity of a step list. -/
def isParitySteps (s : List ℤ) : Bool :=
  decide (s.sum = 0) &&
  s.all (fun v => decide (v = -1 ∨ v = 0 ∨ v = 1)) &&
  (List.range (s.length + 1)).all (fun t =>
    decide (posOfSteps s t = 0 ∨ posOfSteps s t % 2 = (t : ℤ) % 2))

/-- Convert a step list passing `isParitySteps` into a `ParityTraj`. -/
def toParityTraj (s : List ℤ) (h : isParitySteps s = true) : ParityTraj where
  steps := s
  step_valid := by
    simp only [isParitySteps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact h.1.2
  parity_away := by
    intro t ht
    simp only [isParitySteps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    by_cases hle : t ≤ s.length
    · have hmem : t ∈ List.range (s.length + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hle)
      rcases h.2 t hmem with h0 | hp
      · exact absurd h0 ht
      · exact hp
    · have h0 : posOfSteps s t = 0 := by
        simp [posOfSteps, List.take_of_length_le (Nat.le_of_not_le hle), h.1.1]
      exact absurd h0 ht
  ends_at_zero := by
    simp only [isParitySteps, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1

private lemma isParitySteps_of_traj (w : ParityTraj) : isParitySteps w.steps = true := by
  simp only [isParitySteps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨w.ends_at_zero, w.step_valid⟩, fun t _ => ?_⟩
  by_cases h0 : posOfSteps w.steps t = 0
  · exact Or.inl h0
  · exact Or.inr (w.parity_away t h0)

/-- Decidable check that a step list stays on `(-∞, 0]`. -/
def isLeftRaySteps (s : List ℤ) : Bool :=
  (List.range (s.length + 1)).all (fun t => decide (posOfSteps s t ≤ 0))

/-- Decidable check that a step list stays on `[0, +∞)`. -/
def isRightRaySteps (s : List ℤ) : Bool :=
  (List.range (s.length + 1)).all (fun t => decide (0 ≤ posOfSteps s t))

/-- All valid `ParityTraj`s of length `≤ maxLen`. -/
def allParityTrajs (maxLen : ℕ) : List ParityTraj :=
  (allStepLists maxLen).filterMap (fun s =>
    if h : isParitySteps s = true then some (toParityTraj s h) else none)

/-- All valid left-ray (`≤ 0`) `ParityTraj`s of length `≤ maxLen`. -/
def allLeftParityTrajs (maxLen : ℕ) : List ParityTraj :=
  (allStepLists maxLen).filterMap (fun s =>
    if h : isParitySteps s = true ∧ isLeftRaySteps s = true then
      some (toParityTraj s h.1)
    else none)

/-- All valid right-ray (`≥ 0`) `ParityTraj`s of length `≤ maxLen`. -/
def allRightParityTrajs (maxLen : ℕ) : List ParityTraj :=
  (allStepLists maxLen).filterMap (fun s =>
    if h : isParitySteps s = true ∧ isRightRaySteps s = true then
      some (toParityTraj s h.1)
    else none)

private lemma mem_allParityTrajs (maxLen : ℕ) (w : ParityTraj) (hlen : w.steps.length ≤ maxLen) :
    w ∈ allParityTrajs maxLen := by
  rw [allParityTrajs, List.mem_filterMap]
  refine ⟨w.steps, mem_allStepLists maxLen w.steps hlen w.step_valid, ?_⟩
  rw [dif_pos (isParitySteps_of_traj w)]
  cases w; rfl

private lemma mem_allLeftParityTrajs (maxLen : ℕ) (w : ParityTraj)
    (hlen : w.steps.length ≤ maxLen) (hL : ∀ t, posAt w t ≤ 0) :
    w ∈ allLeftParityTrajs maxLen := by
  rw [allLeftParityTrajs, List.mem_filterMap]
  refine ⟨w.steps, mem_allStepLists maxLen w.steps hlen w.step_valid, ?_⟩
  have hray : isLeftRaySteps w.steps = true := by
    simp only [isLeftRaySteps, List.all_eq_true, decide_eq_true_eq]
    intro t _; exact hL t
  rw [dif_pos ⟨isParitySteps_of_traj w, hray⟩]
  cases w; rfl

private lemma mem_allRightParityTrajs (maxLen : ℕ) (w : ParityTraj)
    (hlen : w.steps.length ≤ maxLen) (hR : ∀ t, 0 ≤ posAt w t) :
    w ∈ allRightParityTrajs maxLen := by
  rw [allRightParityTrajs, List.mem_filterMap]
  refine ⟨w.steps, mem_allStepLists maxLen w.steps hlen w.step_valid, ?_⟩
  have hray : isRightRaySteps w.steps = true := by
    simp only [isRightRaySteps, List.all_eq_true, decide_eq_true_eq]
    intro t _; exact hR t
  rw [dif_pos ⟨isParitySteps_of_traj w, hray⟩]
  cases w; rfl

/-! ### 4. Computable Covering Check & Argmin Helper -/

/-- Decidable check that `Y` covers every cell in `supportList D`. -/
def coversDistBool {bounds : ℤ × ℤ} {N : ℕ} (D : DiscreteDist bounds) (Y : StrategyN N) : Bool :=
  (supportList D).all (fun x =>
    (List.range (maxLenN Y + 1)).any (fun t =>
      (List.finRange N).any (fun i => decide (posAt (Y i) t = x))))

private lemma coversDistBool_iff {bounds : ℤ × ℤ} {N : ℕ} (D : DiscreteDist bounds) (Y : StrategyN N) :
    coversDistBool D Y = true ↔ CoversDistN D Y := by
  simp only [coversDistBool, CoversDistN, coversCellN, List.all_eq_true,
             List.any_eq_true, List.mem_range, List.mem_finRange, decide_eq_true_eq]
  constructor
  · intro h x hx
    rcases h x hx with ⟨t, ht, i, _, hi⟩
    exact ⟨i, t, Nat.lt_succ_iff.mp ht, hi⟩
  · intro h x hx
    rcases h x hx with ⟨i, t, ht, hi⟩
    exact ⟨t, Nat.lt_succ_of_le ht, i, trivial, hi⟩

/-- Argmin over a list of candidate `StrategyN N` relative to a baseline `base`. -/
def bestOfList {bounds : ℤ × ℤ} {N : ℕ} (D : DiscreteDist bounds)
    (base : StrategyN N) (cands : List (StrategyN N)) : StrategyN N :=
  cands.foldl (fun best Y =>
    if coversDistBool D Y && decide (expectedReturnTimeN D Y < expectedReturnTimeN D best)
    then Y else best) base

private lemma bestOfList_spec {bounds : ℤ × ℤ} {N : ℕ} (D : DiscreteDist bounds)
    (base : StrategyN N) (hbase : CoversDistN D base) (cands : List (StrategyN N)) :
    CoversDistN D (bestOfList D base cands) ∧
    expectedReturnTimeN D (bestOfList D base cands) ≤ expectedReturnTimeN D base ∧
    (∀ Y ∈ cands, CoversDistN D Y →
      expectedReturnTimeN D (bestOfList D base cands) ≤ expectedReturnTimeN D Y) := by
  unfold bestOfList
  induction cands generalizing base with
  | nil =>
    exact ⟨hbase, le_rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    by_cases hcond : coversDistBool D hd = true ∧
        expectedReturnTimeN D hd < expectedReturnTimeN D base
    · have hif : (coversDistBool D hd &&
          decide (expectedReturnTimeN D hd < expectedReturnTimeN D base)) = true := by
        simp [hcond.1, hcond.2]
      rw [if_pos hif]
      have hhd_cov : CoversDistN D hd := (coversDistBool_iff D hd).mp hcond.1
      rcases ih hd hhd_cov with ⟨h1, h2, h3⟩
      refine ⟨h1, le_trans h2 (le_of_lt hcond.2), ?_⟩
      intro Y hY hYcov
      rcases List.mem_cons.mp hY with rfl | htl
      · exact h2
      · exact h3 Y htl hYcov
    · have hif : (coversDistBool D hd &&
          decide (expectedReturnTimeN D hd < expectedReturnTimeN D base)) = false := by
        by_cases hc : coversDistBool D hd = true
        · have hge : ¬ expectedReturnTimeN D hd < expectedReturnTimeN D base :=
            fun hlt => hcond ⟨hc, hlt⟩
          simp [hc, hge]
        · simp [Bool.eq_false_iff.mpr hc]
      rw [if_neg (by rw [hif]; decide)]
      rcases ih base hbase with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      intro Y hY hYcov
      rcases List.mem_cons.mp hY with rfl | htl
      · have hcb : coversDistBool D Y = true := (coversDistBool_iff D Y).mpr hYcov
        have hge : expectedReturnTimeN D base ≤ expectedReturnTimeN D Y := by
          by_contra hlt
          exact hcond ⟨hcb, not_le.mp hlt⟩
        exact le_trans h2 hge
      · exact h3 Y htl hYcov

/-! ### 5. Globally Optimal N-Person Solver & Formal Proof of Optimality -/

/-- Exact globally optimal `N`-person search algorithm for **any** `N ≥ 1` and
    **any** finite discrete distribution `D : DiscreteDist bounds`. -/
def solveOptimalNPeople {bounds : ℤ × ℤ} (N : ℕ) (D : DiscreteDist bounds) : StrategyN N :=
  let M := horizonCutoff N D
  if h1 : N = 1 then
    h1 ▸
      let cands : List (StrategyN 1) :=
        (allParityTrajs (2 * M)).map (fun w => fun _ => w)
      bestOfList D (baselineOne bounds) cands
  else
    let lefts := allLeftParityTrajs (2 * M)
    let rights := allRightParityTrajs (2 * M)
    let cands : List (StrategyN N) :=
      lefts.flatMap (fun L => rights.map (fun R => embedTwo N L R))
    bestOfList D (baselineTwo N bounds) cands

/-- **Grand Theorem B (Unconditional Global Optimality for All N ≥ 1)**:
    For every `N ≥ 1` and every finite discrete distribution `D : DiscreteDist bounds`,
    `solveOptimalNPeople N D` covers `D` and achieves the exact minimum expected return time
    over ALL covering `N`-person `ParityTraj` strategies. -/
theorem solveOptimalNPeople_isGloballyOptimal {bounds : ℤ × ℤ} {N : ℕ} (hN : 0 < N)
    (D : DiscreteDist bounds) :
    IsGloballyOptimalN D (solveOptimalNPeople N D) := by
  by_cases h1 : N = 1
  · -- Case `N = 1`: exact 1-person optimality via horizon truncation
    subst h1
    let M := horizonCutoff 1 D
    let cands : List (StrategyN 1) := (allParityTrajs (2 * M)).map (fun w => fun _ => w)
    have hdef : solveOptimalNPeople 1 D = bestOfList D (baselineOne bounds) cands := by
      simp [solveOptimalNPeople, M, cands]
    rw [hdef]
    rcases bestOfList_spec D (baselineOne bounds) (baselineOne_covers D) cands with
      ⟨hopt_cov, hopt_le_base, hopt_le_cands⟩
    refine ⟨hopt_cov, ?_⟩
    intro Y hYcov
    by_cases hU : expectedReturnTimeN D Y ≤ expectedReturnTimeN D (baselineOne bounds)
    · -- Truncate `Y` at `M`
      let w' := truncToZero (Y ⟨0, by omega⟩) M
      let Y' : StrategyN 1 := fun _ => w'
      have hY'_eq : Y' = (fun i => truncToZero (Y i) M) := by
        funext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hi]
      have hY'_cov : CoversDistN D Y' := by
        intro x hx
        have hM_x : completionTimeN Y x ≤ M :=
          completionTimeN_le_of_expected_le D Y (expectedReturnTimeN D (baselineOne bounds)) hU x hx
        rw [hY'_eq]
        exact (truncStrategy_completion_le hN Y M x (hYcov x hx) hM_x).1
      have hY'_le : expectedReturnTimeN D Y' ≤ expectedReturnTimeN D Y := by
        have hlist : ∀ l : List ℤ,
            (∀ x ∈ l, x ∈ Int.range bounds.1 (bounds.2 + 1)) →
            (l.map (fun x => D.prob x * (completionTimeN Y' x : ℚ))).sum ≤
            (l.map (fun x => D.prob x * (completionTimeN Y x : ℚ))).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons x xs ih =>
            intro hl
            simp only [List.map_cons, List.sum_cons]
            have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
            have hterm : D.prob x * (completionTimeN Y' x : ℚ) ≤
                D.prob x * (completionTimeN Y x : ℚ) := by
              by_cases hp : D.prob x = 0
              · simp [hp]
              · have hx_mem : x ∈ supportList D := by
                  rw [supportList, List.mem_filter]
                  exact ⟨hl x List.mem_cons_self, by simp [hp]⟩
                have hM_x : completionTimeN Y x ≤ M :=
                  completionTimeN_le_of_expected_le D Y
                    (expectedReturnTimeN D (baselineOne bounds)) hU x hx_mem
                have hle : completionTimeN Y' x ≤ completionTimeN Y x := by
                  rw [hY'_eq]
                  exact (truncStrategy_completion_le hN Y M x (hYcov x hx_mem) hM_x).2
                have hleQ : (completionTimeN Y' x : ℚ) ≤ (completionTimeN Y x : ℚ) := by
                  exact_mod_cast hle
                exact mul_le_mul_of_nonneg_left hleQ (D.nonneg x)
            linarith
        exact hlist (Int.range bounds.1 (bounds.2 + 1)) (fun _ h => h)
      have hmem : Y' ∈ cands := by
        rw [List.mem_map]
        exact ⟨w', mem_allParityTrajs (2 * M) w' (truncToZero_length_le _ M), rfl⟩
      exact le_trans (hopt_le_cands Y' hmem hY'_cov) hY'_le
    · exact le_trans hopt_le_base (le_of_not_ge hU)
  · -- Case `N ≥ 2`: Grand Theorem A (N-to-2 Envelope Reduction) + Horizon Truncation
    have hN2 : 2 ≤ N := by omega
    let M := horizonCutoff N D
    let lefts := allLeftParityTrajs (2 * M)
    let rights := allRightParityTrajs (2 * M)
    let cands : List (StrategyN N) :=
      lefts.flatMap (fun L => rights.map (fun R => embedTwo N L R))
    have hdef : solveOptimalNPeople N D = bestOfList D (baselineTwo N bounds) cands := by
      simp [solveOptimalNPeople, h1, M, lefts, rights, cands]
    rw [hdef]
    rcases bestOfList_spec D (baselineTwo N bounds) (baselineTwo_covers hN2 D) cands with
      ⟨hopt_cov, hopt_le_base, hopt_le_cands⟩
    refine ⟨hopt_cov, ?_⟩
    intro Y hYcov
    by_cases hU : expectedReturnTimeN D Y ≤ expectedReturnTimeN D (baselineTwo N bounds)
    · -- Step 1 (Grand Theorem A): replace `Y` by clamped 2-agent envelope `E = embedTwo N (envLeft Y) (envRight Y)`
      rcases envelope_dominates_N_agents hN2 D Y hYcov with ⟨hE_cov, hE_le⟩
      let E := embedTwo N (envLeft Y) (envRight Y)
      have hEU : expectedReturnTimeN D E ≤ expectedReturnTimeN D (baselineTwo N bounds) :=
        le_trans hE_le hU
      -- Step 2 (Horizon Truncation): truncate `envLeft Y` and `envRight Y` at `M`
      let L' := truncToZero (envLeft Y) M
      let R' := truncToZero (envRight Y) M
      let E' := embedTwo N L' R'
      have hE'_cell : ∀ x ∈ supportList D,
          coversCellN E' x ∧ completionTimeN E' x ≤ completionTimeN E x := by
        intro x hx
        have hM_x : completionTimeN E x ≤ M := by
          have hM_def : M = (expectedReturnTimeN D (baselineTwo N bounds) / minSupportProb D).floor.toNat := by
            simp [M, horizonCutoff, h1]
          rw [hM_def]
          exact completionTimeN_le_of_expected_le D E
            (expectedReturnTimeN D (baselineTwo N bounds)) hEU x hx
        rcases firstVisitN_spec E x (hE_cov x hx) with ⟨_, ⟨i₀, hi₀⟩, _⟩
        let t₀ := firstVisitN E x
        have ht0_le_M : t₀ ≤ M := by
          have hle : agentCompletion (E i₀) x t₀ ≤ completionTimeN E x :=
            agentCompletion_le_completionTimeN E x i₀
          rcases agentCompletion_exists_witness (E i₀) x t₀ with ⟨t, ht_ge, _, hEq⟩
          simp only [returnCostAt] at hEq
          omega
        have hpos_eq : ∀ (j : Fin N) (t : ℕ), t ≤ M → posAt (E' j) t = posAt (E j) t := by
          intro j t ht
          simp only [E', E, embedTwo]
          split_ifs
          · exact posAt_truncToZero_le (envLeft Y) M t ht
          · exact posAt_truncToZero_le (envRight Y) M t ht
          · rfl
        have hmaxE' : M ≤ maxLenN E' := by
          have h0 := le_maxLenN E' ⟨0, hN⟩
          have hE0 : E' ⟨0, hN⟩ = truncToZero (envLeft Y) M := rfl
          have hlen : M ≤ (E' ⟨0, hN⟩).steps.length := by
            rw [hE0]
            simp only [truncToZero, List.length_append, takePadZero_length]
            omega
          exact le_trans hlen h0
        have hpos_i0 : posAt (E' i₀) t₀ = x := by rw [hpos_eq i₀ t₀ ht0_le_M]; exact hi₀
        have hcov' : coversCellN E' x := ⟨i₀, t₀, le_trans ht0_le_M hmaxE', hpos_i0⟩
        have hfv_le : firstVisitN E' x ≤ t₀ := (firstVisitN_spec E' x hcov').2.2 t₀ i₀ hpos_i0
        refine ⟨hcov', ?_⟩
        apply completionTimeN_le E' x (completionTimeN E x)
        intro j
        rcases agentCompletion_exists_witness (E j) x t₀ with ⟨tj, htj_ge, htj_cone, htj_eq⟩
        have htj_cost : returnCostAt (E j) tj ≤ completionTimeN E x := by
          rw [htj_eq]; exact agentCompletion_le_completionTimeN E x j
        have htj_le_M : tj ≤ M := by simp only [returnCostAt] at htj_cost; omega
        have hpos_j : posAt (E' j) tj = posAt (E j) tj := hpos_eq j tj htj_le_M
        have hcone' : |posAt (E' j) tj - x| ≤ (tj : ℤ) - (firstVisitN E' x : ℤ) := by
          rw [hpos_j]; omega
        have hle := agentCompletion_le_of_intercept (E' j) x (firstVisitN E' x) tj
          (le_trans hfv_le htj_ge) hcone'
        have hrc : returnCostAt (E' j) tj = returnCostAt (E j) tj := by
          simp only [returnCostAt, hpos_j]
        rw [hrc] at hle
        exact le_trans hle htj_cost
      have hE'_cov : CoversDistN D E' := fun x hx => (hE'_cell x hx).1
      have hE'_le_E : expectedReturnTimeN D E' ≤ expectedReturnTimeN D E := by
        have hlist : ∀ l : List ℤ,
            (∀ x ∈ l, x ∈ Int.range bounds.1 (bounds.2 + 1)) →
            (l.map (fun x => D.prob x * (completionTimeN E' x : ℚ))).sum ≤
            (l.map (fun x => D.prob x * (completionTimeN E x : ℚ))).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons x xs ih =>
            intro hl
            simp only [List.map_cons, List.sum_cons]
            have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
            have hterm : D.prob x * (completionTimeN E' x : ℚ) ≤
                D.prob x * (completionTimeN E x : ℚ) := by
              by_cases hp : D.prob x = 0
              · simp [hp]
              · have hx_mem : x ∈ supportList D := by
                  rw [supportList, List.mem_filter]
                  exact ⟨hl x List.mem_cons_self, by simp [hp]⟩
                have hleQ : (completionTimeN E' x : ℚ) ≤ (completionTimeN E x : ℚ) := by
                  exact_mod_cast (hE'_cell x hx_mem).2
                exact mul_le_mul_of_nonneg_left hleQ (D.nonneg x)
            linarith
        exact hlist (Int.range bounds.1 (bounds.2 + 1)) (fun _ h => h)
      -- Step 3: `E'` is in `cands`!
      have hL'_mem : L' ∈ lefts :=
        mem_allLeftParityTrajs (2 * M) L' (truncToZero_length_le _ M)
          (truncToZero_nonpos _ M (fun t => by rw [posAt_envLeft]; exact envLeftPos_nonpos Y t))
      have hR'_mem : R' ∈ rights :=
        mem_allRightParityTrajs (2 * M) R' (truncToZero_length_le _ M)
          (truncToZero_nonneg _ M (fun t => by rw [posAt_envRight]; exact envRightPos_nonneg Y t))
      have hE'_mem : E' ∈ cands := by
        rw [List.mem_flatMap]
        exact ⟨L', hL'_mem, List.mem_map.mpr ⟨R', hR'_mem, rfl⟩⟩
      exact le_trans (hopt_le_cands E' hE'_mem hE'_cov) (le_trans hE'_le_E hE_le)
    · exact le_trans hopt_le_base (le_of_not_ge hU)

/-! ### 6. Fast Polynomial-Time Synchronized Check-In DP (`O(n_L^2 * n_R^2)`) for Large Grids -/

/-- Build a synchronized round-based separated-ray pair `(L, R)` from a list of round depths
    `rounds : List (ℕ × ℕ)`, where in round `(dL, dR)` Agent 0 goes `0 → -dL → 0` (padded with
    `0`s at `0` if `dL < dR`) and Agent 1 goes `0 → dR → 0` (padded if `dR < dL`). -/
def syncRoundsToSteps (rounds : List (ℕ × ℕ)) : List ℤ × List ℤ :=
  rounds.foldl (fun (accL, accR) (dL, dR) =>
    let dMax := max dL dR
    let padL := 2 * (dMax - dL)
    let padR := 2 * (dMax - dR)
    let segL := List.replicate dL (-1 : ℤ) ++ List.replicate dL (1 : ℤ) ++ List.replicate padL (0 : ℤ)
    let segR := List.replicate dR (1 : ℤ) ++ List.replicate dR (-1 : ℤ) ++ List.replicate padR (0 : ℤ)
    (accL ++ segL, accR ++ segR)) ([], [])

/-- Expected return time of a synchronized round schedule `rounds` (exact closed form):
    when a new cell `x` is discovered in round `(dL, dR)` starting at cumulative time `T`,
    both agents return to `0` at `T + 2 * max dL dR` if the other side is active, or
    `T + 2 * |x|` if the other side is already exhausted (`d_other = 0`). -/
def syncRoundsExpectedCost {bounds : ℤ × ℤ} (D : DiscreteDist bounds)
    (rounds : List (ℕ × ℕ)) : ℚ :=
  let rec go (rs : List (ℕ × ℕ)) (covL covR : ℕ) (tCum : ℕ) (acc : ℚ) : ℚ :=
    match rs with
    | [] => acc
    | (dL, dR) :: rest =>
      let newL := (List.range (dL - covL)).map (fun k => -((covL + k + 1 : ℕ) : ℤ))
      let newR := (List.range (dR - covR)).map (fun k => ((covR + k + 1 : ℕ) : ℤ))
      let costL : ℚ := (newL.map (fun x =>
        D.prob x * ((tCum + if dR = 0 then 2 * x.natAbs else 2 * max dL dR : ℕ) : ℚ))).sum
      let costR : ℚ := (newR.map (fun x =>
        D.prob x * ((tCum + if dL = 0 then 2 * x.natAbs else 2 * max dL dR : ℕ) : ℚ))).sum
      go rest (max covL dL) (max covR dR) (tCum + 2 * max dL dR) (acc + costL + costR)
  go rounds 0 0 0 0

/-- Polynomial-time (`O(n_L^2 * n_R^2)`) bottom-up DP over synchronized check-in schedules
    for large grids, returning the optimal round list `(dL, dR)` and its expected return time. -/
def syncDPTableSolve {bounds : ℤ × ℤ} (D : DiscreteDist bounds) :
    ℚ × List (ℕ × ℕ) :=
  let nL := (-bounds.1).toNat
  let nR := bounds.2.toNat
  let tailMass (l r : ℕ) : ℚ :=
    ((Int.range bounds.1 (-(l : ℤ))).map D.prob).sum +
    ((Int.range ((r : ℤ) + 1) (bounds.2 + 1)).map D.prob).sum
  let rec buildTable (l : ℕ) (tbl : Array (Array (ℚ × List (ℕ × ℕ)))) :
      Array (Array (ℚ × List (ℕ × ℕ))) :=
    let row := (List.range (nR + 1)).reverse.foldl (fun (rowArr : Array (ℚ × List (ℕ × ℕ))) r =>
      if l = nL ∧ r = nR then
        rowArr.set! r (0, [])
      else
        let candsL := if l < nL then (List.range (nL - l)).map (fun k => l + k + 1) else [0]
        let candsR := if r < nR then (List.range (nR - r)).map (fun k => r + k + 1) else [0]
        let pairs : List (ℕ × ℕ) :=
          (if l < nL then candsL.map (fun dL => (dL, 0)) else []) ++
          (if r < nR then candsR.map (fun dR => (0, dR)) else []) ++
          (if l < nL ∧ r < nR then
            candsL.flatMap (fun dL => candsR.map (fun dR => (dL, dR)))
          else [])
        let best := pairs.foldl (fun (bestCost, bestRs) (dL, dR) =>
          let nextL := max l dL
          let nextR := max r dR
          let (subCost, subRs) :=
            if nextL = l then rowArr[nextR]!
            else (tbl[nextL]!)[nextR]!
          let newL := (List.range (nextL - l)).map (fun k => -((l + k + 1 : ℕ) : ℤ))
          let newR := (List.range (nextR - r)).map (fun k => ((r + k + 1 : ℕ) : ℤ))
          let stepCost : ℚ :=
            (newL.map (fun x =>
              D.prob x * ((if dR = 0 then 2 * x.natAbs else 2 * max dL dR : ℕ) : ℚ))).sum +
            (newR.map (fun x =>
              D.prob x * ((if dL = 0 then 2 * x.natAbs else 2 * max dL dR : ℕ) : ℚ))).sum +
            tailMass nextL nextR * ((2 * max dL dR : ℕ) : ℚ) + subCost
          if bestRs.isEmpty ∨ stepCost < bestCost then
            (stepCost, (dL, dR) :: subRs)
          else
            (bestCost, bestRs)) (0, [])
        rowArr.set! r best) (Array.replicate (nR + 1) (0, []))
    let tbl' := tbl.set! l row
    match l with
    | 0 => tbl'
    | l' + 1 => buildTable l' tbl'
  let initTbl := Array.replicate (nL + 1) (Array.replicate (nR + 1) (0, []))
  let finalTbl := buildTable nL initTbl
  (finalTbl[0]!)[0]!

end FindingRandomParticle.NPeople
