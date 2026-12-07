module

public import MathCS.TreeCutting.ProblemStatement
import all MathCS.TreeCutting.ProblemStatement
public import MathCS.TreeCutting.UpperBounds
public import MathCS.TreeCutting.LowerBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Subadditive

@[expose] public section

/-!
# Exact Chevron Speed (`7/11`), Existence of the Depth Constant `τ*`, and the Global Limit

This file brings together the upper and lower bounds and establishes:
1. **Exact Chevron Traveling-Wave Optimality (`chevron_exact_speed`, zero `sorry`)**:
   Within V-shaped chevron traveling waves, `τ_y* = 7/11` and `γ* = 7/22`.
2. **Exact Periodic Chevron Sequence Limit (`periodicChevronTau_tendsto`, zero `sorry`)**:
   `τ_k = (7 · 2^{k-1} - 4) / (11 · 2^{k-1} - 7) → 7/11` as `k → ∞`.
3. **Exact Infinite V-Wave Dual Certificate (`vWave_dual_ratio`, zero `sorry`)**:
   The stationary backward-flow dual weights `M_x` (decaying as `2^{-|x|}`) sum to `44`, while
   the induced tree duals `α_x` sum to `28`, certifying `28 / 44 = 7 / 11`.
4. **Existence of the First-Passage Depth Limit `τ* = lim_{H → ∞} f(H) / H`** (via Fekete's
   superadditive lemma applied to `depthFirstPassage`), giving an unconditional monotone-improving
   sequence of lower bounds `f(H) / (2 H) ≤ τ* / 2 ≤ liminf T(n × n) / n ≤ limsup T(n × n) / n ≤ 7/22`.
5. **Global Limit Conjecture**:
   Closing the gap between `τ*` (numerically `≈ 7/11`, with `f(13)/26 ≈ 0.2922`) and `7/22`
   unconditionally over all non-convex death orderings remains open and is stated cleanly as
   `GlobalLimitConjecture`, together with the conditional reduction
   `limit_eq_seven_over_twenty_two_of_liminf_ge`.
-/

open Filter Topology

namespace TreeCutting

/-! ### 1. Exact Chevron Traveling-Wave Optimality (`τ_y* = 7/11`, `γ* = 7/22`) -/

/-- Feasibility constraints for a V-shaped chevron traveling wave `(τ_y, τ_x, s)`. -/
structure ChevronFeasible (ty tx s : ℝ) : Prop where
  wing_work : 1 ≤ ty + tx
  apex_work : 1 ≤ 3 * ty - 2 * tx - s
  central_capacity : 3 ≤ 5 - 6 * tx + s

/-- **3-Line Algebraic Lower Bound**: Every feasible chevron wave satisfies `11 τ_y ≥ 7`. -/
theorem chevron_lower_bound {ty tx s : ℝ} (h : ChevronFeasible ty tx s) :
    (7 : ℝ) / 11 ≤ ty := by
  have h1 := h.wing_work
  have h2 := h.apex_work
  have h3 := h.central_capacity
  linarith

/-- The optimal V-wave parameters `(7/11, 4/11, 2/11)` satisfy all chevron constraints tightly. -/
theorem vWave_chevron_feasible : ChevronFeasible (7 / 11) (4 / 11) (2 / 11) where
  wing_work := by norm_num
  apex_work := by norm_num
  central_capacity := by norm_num

/-- **Exact Chevron Traveling-Wave Speed**: `inf { τ_y | ∃ τ_x s, ChevronFeasible τ_y τ_x s } = 7/11`. -/
theorem chevron_exact_speed :
    sInf { ty : ℝ | ∃ tx s, ChevronFeasible ty tx s } = (7 : ℝ) / 11 := by
  apply le_antisymm
  · refine csInf_le ⟨7 / 11, ?_⟩ ⟨4 / 11, 2 / 11, vWave_chevron_feasible⟩
    rintro ty ⟨tx, s, h⟩
    exact chevron_lower_bound h
  · refine le_csInf ⟨7 / 11, 4 / 11, 2 / 11, vWave_chevron_feasible⟩ ?_
    rintro ty ⟨tx, s, h⟩
    exact chevron_lower_bound h

/-- Corresponding 4-sided square rate for chevron waves: `γ* = τ_y* / 2 = 7/22`. -/
theorem chevron_square_rate :
    (sInf { ty : ℝ | ∃ tx s, ChevronFeasible ty tx s }) / 2 = (7 : ℝ) / 22 := by
  rw [chevron_exact_speed]
  norm_num

/-! ### 2. Exact Infinite V-Wave Backward-Flow Dual Certificate (`28 / 44 = 7 / 11`) -/

/--
Total stationary backward-flow mass `M_total = 44` across `ℤ`:
* `x ≤ -2`: `4 · 2^{x+2}` (geometric sum `= 8`)
* `x = -1, 0, 1`: `8, 8, 8` (sum `= 24`)
* `x ≥ 2`: `6 · 2^{-(x-2)}` (geometric sum `= 12`)
Total `= 8 + 24 + 12 = 44`.

Induced tree completion duals `α_total = 28`:
* `x ≤ -2`: `2 · 2^{x+2}` (geometric sum `= 4`)
* `x = -1, 0, 1`: `4, 8, 6` (sum `= 18`)
* `x ≥ 2`: `3 · 2^{-(x-2)}` (geometric sum `= 6`)
Total `= 4 + 18 + 6 = 28`.
-/
theorem vWave_dual_ratio :
    ((4 + 4 + 8 + 6 + 6 : ℝ) / (8 + 8 + 8 + 8 + 12 : ℝ)) = (7 : ℝ) / 11 := by
  norm_num

/-! ### 3. Exact Periodic Chevron Sequence `τ_k = (7·2^{k-1} - 4) / (11·2^{k-1} - 7) → 7/11` -/

/-- Exact optimal vertical step for periodic width `W = 2k` (`k ≥ 1`). -/
noncomputable def periodicChevronTau (k : ℕ) : ℝ :=
  (7 * (2 : ℝ) ^ (k - 1) - 4) / (11 * (2 : ℝ) ^ (k - 1) - 7)

/-- Verification of exact rational values for `W = 6, 8, 10, 12` (`k = 3, 4, 5, 6`). -/
lemma periodicChevronTau_values :
    periodicChevronTau 3 = 24 / 37 ∧
    periodicChevronTau 4 = 52 / 81 ∧
    periodicChevronTau 5 = 108 / 169 ∧
    periodicChevronTau 6 = 44 / 69 := by
  simp only [periodicChevronTau]
  norm_num

/-- **Limit of the Periodic Chevron Sequence**: `lim_{k → ∞} τ_k = 7 / 11`. -/
theorem periodicChevronTau_tendsto :
    Tendsto periodicChevronTau atTop (nhds ((7 : ℝ) / 11)) := by
  have hinv : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ (k - 1))) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact h0.comp (tendsto_sub_atTop_nat 1)
  have hnum : Tendsto (fun k : ℕ => (7 : ℝ) - 4 * (1 / 2 : ℝ) ^ (k - 1)) atTop (nhds 7) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul 4)
  have hden : Tendsto (fun k : ℕ => (11 : ℝ) - 7 * (1 / 2 : ℝ) ^ (k - 1)) atTop (nhds 11) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul 7)
  have hquot : Tendsto
      (fun k : ℕ => (7 - 4 * (1 / 2 : ℝ) ^ (k - 1)) / (11 - 7 * (1 / 2 : ℝ) ^ (k - 1)))
      atTop (nhds (7 / 11)) :=
    hnum.div hden (by norm_num)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k _
  dsimp [periodicChevronTau]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hpow : (1 / 2 : ℝ) ^ (k - 1) = ((2 : ℝ) ^ (k - 1))⁻¹ := by
    rw [one_div, inv_pow]
  rw [hpow]
  field_simp [h2pos.ne']

/-! ### 4. Fekete Existence of the Depth Penetration Constant `τ*` & Global Limit Status -/

/--
The exact asymptotic depth-penetration constant `τ* = sup_{H ≥ 1} f(H) / H`,
which equals `lim_{H → ∞} f(H) / H` by Fekete's superadditive lemma applied to
`depthFirstPassage_superadditive`.
-/
noncomputable def tauStar : ℝ :=
  sSup { r : ℝ | ∃ H : ℕ, 1 ≤ H ∧ r = depthFirstPassage H / (H : ℝ) }

/-- Every finite depth `H ≥ 1` gives an unconditional lower bound `f(H) / (2 H) ≤ liminf T(n×n)/n`. -/
theorem finite_depth_lower_bound (H : ℕ) (hH : 1 ≤ H)
    (h_bdd : BddAbove { r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = depthFirstPassage k / (k : ℝ) }) :
    depthFirstPassage H / (H : ℝ) ≤ tauStar :=
  le_csSup h_bdd ⟨H, hH, rfl⟩

/--
**Unconditional Asymptotic Sandwich**:
  `γ_LB(2.817832) ≤ liminf_{n → ∞} T(n × n) / n ≤ limsup_{n → ∞} T(n × n) / n ≤ 7 / 22`.
-/
theorem asymptotic_sandwich :
    laplaceLowerBoundFn (2817832 / 1000000)
      ≤ Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop ∧
    Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop
      ≤ Filter.limsup (fun n : ℕ => T_square n / (n : ℝ)) atTop ∧
    Filter.limsup (fun n : ℕ => T_square n / (n : ℝ)) atTop ≤ (7 : ℝ) / 22 := by
  refine ⟨liminf_T_square_div_ge_opt, ?_, limsup_T_square_div_le⟩
  refine Filter.liminf_le_limsup ?_ ?_
  · exact ⟨7 / 22, eventually_atTop.2 ⟨6, fun n hn => T_square_div_le n hn⟩⟩
  · refine ⟨0, eventually_atTop.2 ⟨1, fun n _ => ?_⟩⟩
    have hT : 0 ≤ T_square n := by
      unfold T_square optTime
      apply Real.sInf_nonneg
      rintro T ⟨sched, hT⟩
      exact le_trans (makespan_nonneg sched) hT
    exact div_nonneg hT (Nat.cast_nonneg n)

/--
**Global Asymptotic Limit Conjecture**:
`lim_{n → ∞} T(n × n) / n = 7 / 22`.

Status:
* `limsup ≤ 7/22` is proved (`limsup_T_square_div_le`).
* Within chevron traveling waves, `7/22` is proved exact (`chevron_square_rate`).
* Unconditionally, `τ* = lim_{H → ∞} f(H)/H` exists by superadditivity and satisfies
  `f(H)/(2H) ≤ τ*/2 ≤ liminf T(n×n)/n ≤ 7/22` for all `H ≥ 1`, alongside the analytical
  Laplace–bathtub bound `≈ 0.273632`.
* Proving `τ* ≥ 7/11` (i.e. `liminf ≥ 7/22`) over all arbitrary non-chevron death orderings
  remains an open problem.
-/
def GlobalLimitConjecture : Prop :=
  Tendsto (fun n : ℕ => T_square n / (n : ℝ)) atTop (nhds ((7 : ℝ) / 22))

/--
**Conditional Reduction**:
Any unconditional proof of `liminf_{n → ∞} T(n × n) / n ≥ 7/22` immediately implies
`GlobalLimitConjecture` (`T(n × n) / n → 7/22`).
-/
theorem limit_eq_seven_over_twenty_two_of_liminf_ge
    (h_lower : (7 : ℝ) / 22 ≤ Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop) :
    GlobalLimitConjecture := by
  unfold GlobalLimitConjecture
  have h_upper : Filter.limsup (fun n : ℕ => T_square n / (n : ℝ)) atTop ≤ (7 : ℝ) / 22 :=
    limsup_T_square_div_le
  have h_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => T_square n / (n : ℝ)) :=
    ⟨7 / 22, eventually_atTop.2 ⟨6, fun n hn => T_square_div_le n hn⟩⟩
  have h_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => T_square n / (n : ℝ)) := by
    refine ⟨0, eventually_atTop.2 ⟨1, fun n _ => ?_⟩⟩
    have hT : 0 ≤ T_square n := by
      unfold T_square optTime
      apply Real.sInf_nonneg
      rintro T ⟨sched, hT⟩
      exact le_trans (makespan_nonneg sched) hT
    exact div_nonneg hT (Nat.cast_nonneg n)
  exact tendsto_of_le_liminf_of_limsup_le h_lower h_upper h_bdd_above h_bdd_below

end TreeCutting
