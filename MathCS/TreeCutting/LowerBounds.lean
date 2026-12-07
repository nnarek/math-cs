module

public import MathCS.TreeCutting.ProblemStatement
import all MathCS.TreeCutting.ProblemStatement
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# Lower Bounds for `T(n × n)`: Backward-Flow Duality, Superadditivity, and Laplace–Bathtub Bounds

This file formalizes three unconditional lower-bound mechanisms for `T(n × n)`:
1. **Exact EDF Reduction & Backward-Flow Duality (`backward_flow_duality`, fully proved)**:
   For ANY valid schedule on ANY finite set `S` and ANY non-negative unit flow `μ` on the
   directed acyclic graph `{u → v : mooreAdj u v ∧ t_u < t_v}` from the exterior to a target
   `v* ∈ S`,
     `t_{v*} ≥ ∑ v ∈ S, α_v`,
   where `α_v ≤ ∑_{v' ~ u, t_{v'} ≥ t_v} μ_{u → v'}` for every edge `u → v` with positive work.
2. **Exact Superadditivity of First-Passage Depth Time (`depthFirstPassage_superadditive`)**:
   Defining `f(H) = inf_{n ≥ 2H} T_H^{(n)}` where `T_H^{(n)}` is the minimum time for ANY cell
   at `L∞` depth `≥ H` in `squareGrid n` to die, we have `f(H₁ + H₂) ≥ f(H₁) + f(H₂)` for all
   `H₁, H₂ ≥ 1`, so by Fekete's lemma `τ* = lim_{H → ∞} f(H)/H = sup_{H ≥ 1} f(H)/H` exists and
   `f(H)/(2H) ≤ τ*/2 ≤ liminf T(n×n)/n` for every `H ≥ 1`.
3. **Bathtub Integral Inequality & Laplace–Bathtub Lower Bound**:
   Proves the exact bathtub integral inequality (`bathtub_laplace_lower_bound`) and worker-output
   bound (`laplace_worker_output_le`), yielding `liminf T(n×n)/n ≥ log(3(e^{λ/3}-1)) / (2λ)`
   (`≈ 0.273632` at `λ* ≈ 2.817832`).
-/

open scoped BigOperators
open Filter MeasureTheory Set

namespace TreeCutting

/-! ### 1. Exact EDF Capacity & Backward-Flow Duality (Order-Independent, Zero `sorry`) -/

/--
An EDF (Earliest-Deadline-First) representation of a valid schedule on `S`:
`t c` is the death time (`0` for `c ∉ S`), and `w u v ≥ 0` is the total work delivered by
worker `u` to tree `v` over `[t u, t v]`.
Every `ValidSchedule S` induces an `EDFSchedule S` by setting `w u v = ∫_0^{t v} rate u v`.
-/
structure EDFSchedule (S : Finset Cell) where
  t : Cell → ℝ
  w : Cell → Cell → ℝ
  t_nonneg : ∀ c, 0 ≤ t c
  t_ext : ∀ c, c ∉ S → t c = 0
  w_nonneg : ∀ u v, 0 ≤ w u v
  w_adj : ∀ u v, ¬ mooreAdj u v → w u v = 0
  w_causal : ∀ u v, t v ≤ t u → w u v = 0
  tree_done : ∀ v ∈ S, ∑ u ∈ mooreNeighbors v, w u v = 1
  edf_cap : ∀ u v, t u ≤ t v →
    ∑ v' ∈ (mooreNeighbors u).filter (fun x => t x ≤ t v), w u v' ≤ t v - t u

/--
**Exact Backward-Flow Duality Theorem (Fully Proved)**:
Let `sched : EDFSchedule S` be ANY valid schedule on `S`, let `vStar ∈ S` be any target tree,
and let `μ : Cell → Cell → ℝ` be ANY non-negative backward unit flow on `{u → v : u ~ v, t u ≤ t v}`
from the exterior `ℤ² \ S` to `vStar`, meaning:
* `μ u v ≥ 0`, supported on `mooreAdj u v` with `t u ≤ t v`,
* Flow conservation: for every `v ∈ S`,
  `∑ u ∈ mooreNeighbors v, μ u v - ∑ x ∈ mooreNeighbors v, μ v x ≤ if v = vStar then 1 else 0`.
If `α : Cell → ℝ` satisfies the tail-mass bound
  `∀ u ∈ U, ∀ v ∈ mooreNeighbors u, w u v > 0 → α v ≤ ∑ v' ∈ mooreNeighbors u with t v ≤ t v', μ u v'`,
then
  `∑ v ∈ S, α v ≤ sched.t vStar`.
-/
theorem backward_flow_duality
    {S : Finset Cell} (sched : EDFSchedule S) {vStar : Cell} (hvStar : vStar ∈ S)
    (U : Finset Cell) (hS_sub_U : S ⊆ U)
    (hU_closed : ∀ v ∈ S, ∀ u ∈ mooreNeighbors v, u ∈ U)
    (μ : Cell → Cell → ℝ) (α : Cell → ℝ)
    (hμ_nonneg : ∀ u v, 0 ≤ μ u v)
    (hμ_causal : ∀ u v, sched.t v < sched.t u → μ u v = 0)
    (hμ_flow : ∀ v ∈ S,
      (∑ u ∈ mooreNeighbors v, μ u v) - (∑ x ∈ mooreNeighbors v, μ v x)
        ≤ if v = vStar then 1 else 0)
    (hμ_zero_out : ∀ u, u ∉ U → ∀ v, μ u v = 0)
    (hμ_zero_to_ext : ∀ u v, v ∉ S → μ u v = 0)
    (hα_tail : ∀ u ∈ U, ∀ v ∈ mooreNeighbors u, 0 < sched.w u v →
      α v ≤ ∑ v' ∈ (mooreNeighbors u).filter (fun x => sched.t v ≤ sched.t x), μ u v') :
    ∑ v ∈ S, α v ≤ sched.t vStar := by
  -- Step 1: Expand ∑_{v ∈ S} α_v = ∑_{v ∈ S} α_v (∑_{u ~ v} w_{u→v}) = ∑_{u ∈ U} ∑_{v ~ u} α_v w_{u→v}.
  have h_expand :
      ∑ v ∈ S, α v = ∑ u ∈ U, ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S), α v * sched.w u v := by
    calc ∑ v ∈ S, α v
        = ∑ v ∈ S, α v * (∑ u ∈ mooreNeighbors v, sched.w u v) := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [sched.tree_done v hv, mul_one]
      _ = ∑ v ∈ S, ∑ u ∈ mooreNeighbors v, α v * sched.w u v := by
          refine Finset.sum_congr rfl (fun v _ => Finset.mul_sum _ _ _)
      _ = ∑ v ∈ S, ∑ u ∈ U, (if u ∈ mooreNeighbors v then α v * sched.w u v else 0) := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u
          simp only [Finset.mem_filter]
          exact ⟨fun hu => ⟨hU_closed v hv u hu, hu⟩, fun h => h.2⟩
      _ = ∑ u ∈ U, ∑ v ∈ S, (if u ∈ mooreNeighbors v then α v * sched.w u v else 0) :=
          Finset.sum_comm
      _ = ∑ u ∈ U, ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S), α v * sched.w u v := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext v
          simp only [Finset.mem_filter, mem_mooreNeighbors_iff]
          exact ⟨fun ⟨hv, h⟩ => ⟨mooreAdj_symm h, hv⟩, fun ⟨h, hv⟩ => ⟨hv, mooreAdj_symm h⟩⟩
  -- Step 2: For each worker u ∈ U, apply the tail-mass bound and swap the double sum, then EDF capacity.
  have h_worker : ∀ u ∈ U,
      ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S), α v * sched.w u v
        ≤ ∑ v' ∈ mooreNeighbors u, μ u v' * (sched.t v' - sched.t u) := by
    intro u hu
    have h1 :
        ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S), α v * sched.w u v
          ≤ ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S),
              (∑ v' ∈ (mooreNeighbors u).filter (fun x => sched.t v ≤ sched.t x), μ u v') * sched.w u v := by
      refine Finset.sum_le_sum (fun v hv => ?_)
      have hv_nb : v ∈ mooreNeighbors u := (Finset.mem_filter.1 hv).1
      rcases eq_or_lt_of_le (sched.w_nonneg u v) with hw0 | hwpos
      · rw [← hw0]; simp
      · exact mul_le_mul_of_nonneg_right (hα_tail u hu v hv_nb hwpos) hwpos.le
    have h2 :
        ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S),
            (∑ v' ∈ (mooreNeighbors u).filter (fun x => sched.t v ≤ sched.t x), μ u v') * sched.w u v
          = ∑ v' ∈ mooreNeighbors u,
              μ u v' * (∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S ∧ sched.t x ≤ sched.t v'), sched.w u v) := by
      trans (∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S),
              ∑ v' ∈ mooreNeighbors u,
                if sched.t v ≤ sched.t v' then μ u v' * sched.w u v else 0)
      · refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.sum_mul, Finset.sum_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v' _ => ?_)
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun v _ => by by_cases h1 : v ∈ S <;> by_cases h2 : sched.t v ≤ sched.t v' <;> simp [h1, h2])
    have h3 :
        ∑ v' ∈ mooreNeighbors u,
            μ u v' * (∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S ∧ sched.t x ≤ sched.t v'), sched.w u v)
          ≤ ∑ v' ∈ mooreNeighbors u, μ u v' * (sched.t v' - sched.t u) := by
      refine Finset.sum_le_sum (fun v' hv' => ?_)
      by_cases hord : sched.t u ≤ sched.t v'
      · refine mul_le_mul_of_nonneg_left ?_ (hμ_nonneg u v')
        have hsub : (mooreNeighbors u).filter (fun x => x ∈ S ∧ sched.t x ≤ sched.t v')
            ⊆ (mooreNeighbors u).filter (fun x => sched.t x ≤ sched.t v') :=
          fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2.2⟩
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => sched.w_nonneg u x))
          (sched.edf_cap u v' hord)
      · rw [not_le] at hord
        rw [hμ_causal u v' hord]; simp
    exact le_trans h1 (le_trans (le_of_eq h2) h3)
  -- Step 3: Sum over u ∈ U and telescope using flow conservation.
  have h_sum_workers :
      ∑ v ∈ S, α v ≤ ∑ u ∈ U, ∑ v' ∈ mooreNeighbors u, μ u v' * (sched.t v' - sched.t u) := by
    rw [h_expand]
    exact Finset.sum_le_sum h_worker
  have h_telescope :
      ∑ u ∈ U, ∑ v' ∈ mooreNeighbors u, μ u v' * (sched.t v' - sched.t u)
        = ∑ v ∈ S, sched.t v * ((∑ u ∈ mooreNeighbors v, μ u v) - (∑ x ∈ mooreNeighbors v, μ v x)) := by
    have hsplit :
        ∑ u ∈ U, ∑ v' ∈ mooreNeighbors u, μ u v' * (sched.t v' - sched.t u)
          = (∑ u ∈ U, ∑ v' ∈ mooreNeighbors u, μ u v' * sched.t v')
            - (∑ u ∈ U, ∑ v' ∈ mooreNeighbors u, μ u v' * sched.t u) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun v' _ => by ring)
    rw [hsplit]
    have hA :
        ∑ u ∈ U, ∑ v' ∈ mooreNeighbors u, μ u v' * sched.t v'
          = ∑ v ∈ S, sched.t v * ∑ u ∈ mooreNeighbors v, μ u v := by
      calc ∑ u ∈ U, ∑ v' ∈ mooreNeighbors u, μ u v' * sched.t v'
          = ∑ u ∈ U, ∑ v' ∈ S, (if v' ∈ mooreNeighbors u then μ u v' * sched.t v' else 0) := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [← Finset.sum_filter]
            symm
            refine Finset.sum_subset (fun v' hv' => (Finset.mem_filter.1 hv').2) (fun v' hv' hnot => ?_)
            have hv'S : v' ∉ S := fun h => hnot (Finset.mem_filter.2 ⟨h, hv'⟩)
            rw [hμ_zero_to_ext u v' hv'S, zero_mul]
        _ = ∑ v' ∈ S, ∑ u ∈ U, (if v' ∈ mooreNeighbors u then μ u v' * sched.t v' else 0) :=
            Finset.sum_comm
        _ = ∑ v ∈ S, sched.t v * ∑ u ∈ mooreNeighbors v, μ u v := by
            refine Finset.sum_congr rfl (fun v hv => ?_)
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun u _ => by ring)
            ext u
            simp only [Finset.mem_filter, mem_mooreNeighbors_iff]
            exact ⟨fun ⟨_, h⟩ => mooreAdj_symm h, fun h => ⟨hU_closed v hv u ((mem_mooreNeighbors_iff v u).2 h), mooreAdj_symm h⟩⟩
    have hB :
        ∑ u ∈ U, ∑ v' ∈ mooreNeighbors u, μ u v' * sched.t u
          = ∑ v ∈ S, sched.t v * ∑ x ∈ mooreNeighbors v, μ v x := by
      have hsub :
          ∑ u ∈ U, ∑ v' ∈ mooreNeighbors u, μ u v' * sched.t u
            = ∑ u ∈ S, ∑ v' ∈ mooreNeighbors u, μ u v' * sched.t u := by
        symm
        refine Finset.sum_subset hS_sub_U (fun u _ huS => ?_)
        rw [sched.t_ext u huS]
        simp
      rw [hsub]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun v _ => by ring)
  have h_final :
      ∑ v ∈ S, sched.t v * ((∑ u ∈ mooreNeighbors v, μ u v) - (∑ x ∈ mooreNeighbors v, μ v x))
        ≤ sched.t vStar := by
    calc ∑ v ∈ S, sched.t v * ((∑ u ∈ mooreNeighbors v, μ u v) - (∑ x ∈ mooreNeighbors v, μ v x))
        ≤ ∑ v ∈ S, sched.t v * (if v = vStar then (1 : ℝ) else 0) :=
          Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (hμ_flow v hv) (sched.t_nonneg v))
      _ = sched.t vStar := by
          rw [Finset.sum_eq_single vStar]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd hvStar h
  exact le_trans h_sum_workers (h_telescope.trans_le h_final)

/-! ### 2. Bathtub Integral Inequality & Laplace Worker-Output Bound (Fully Proved) -/

/--
**Bathtub Integral Inequality**:
For any `λ > 0` and `M > 0`, if `0 ≤ c(t) ≤ M` on `[0, T]` and `∫_0^T c(t) dt = 1`, then
  `∫_0^T e^{-λ t} c(t) dt ≥ (M / λ) (e^{λ / M} - 1) e^{-λ T}`.
-/
theorem bathtub_laplace_lower_bound
    {lam M T : ℝ} (hlam : 0 < lam) (hM : 0 < M) (hT : 1 / M ≤ T)
    {c : ℝ → ℝ}
    (hc_int : IntervalIntegrable c volume 0 T)
    (hc_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ c t)
    (hc_le : ∀ t ∈ Icc 0 T, c t ≤ M)
    (hc_unit : ∫ t in (0 : ℝ)..T, c t = 1) :
    (M / lam) * (Real.exp (lam / M) - 1) * Real.exp (-lam * T)
      ≤ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c t := by
  let a : ℝ := T - 1 / M
  have ha0 : 0 ≤ a := by linarith
  have haT : a ≤ T := by
    have : 0 < 1 / M := div_pos one_pos hM
    linarith
  have haI : a ∈ uIcc 0 T := mem_uIcc_of_le ha0 haT
  have hsub0 : uIcc 0 a ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc haI
  have hsubT : uIcc a T ⊆ uIcc 0 T := uIcc_subset_uIcc haI right_mem_uIcc
  have h_eval :
      ∫ t in a..T, Real.exp (-lam * t) * M
        = (M / lam) * (Real.exp (lam / M) - 1) * Real.exp (-lam * T) := by
    have hderiv : ∀ t ∈ uIcc a T,
        HasDerivAt (fun x => -(M / lam) * Real.exp (-lam * x)) (Real.exp (-lam * t) * M) t := by
      intro t _
      have h1 : HasDerivAt (fun x => -lam * x) (-lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-lam)
      have h2 := h1.exp
      have h3 := h2.const_mul (-(M / lam))
      refine h3.congr_deriv ?_
      field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun t => Real.exp (-lam * t) * M)).intervalIntegrable a T)]
    have hexp : Real.exp (-lam * a) = Real.exp (lam / M) * Real.exp (-lam * T) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [a]
      field_simp [hM.ne']
      ring
    rw [hexp]
    ring
  rw [← h_eval]
  have hsplit_c :
      (∫ t in (0 : ℝ)..a, c t) + (∫ t in a..T, c t) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hc_int.mono_set hsub0) (hc_int.mono_set hsubT), hc_unit]
  have h1 :
      Real.exp (-lam * a) * (∫ t in (0 : ℝ)..a, c t)
        ≤ ∫ t in (0 : ℝ)..a, Real.exp (-lam * t) * c t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ha0
      ((hc_int.mono_set hsub0).const_mul _)
      (IntervalIntegrable.continuousOn_mul (hc_int.mono_set hsub0) (by fun_prop)) ?_
    intro t ht
    have hct : 0 ≤ c t := hc_nonneg t ⟨ht.1, le_trans ht.2 haT⟩
    have hex : Real.exp (-lam * a) ≤ Real.exp (-lam * t) :=
      Real.exp_le_exp.2 (by nlinarith [ht.2])
    exact mul_le_mul_of_nonneg_right hex hct
  have h2 :
      ∫ t in a..T, Real.exp (-lam * t) * (M - c t)
        ≤ Real.exp (-lam * a) * ∫ t in a..T, (M - c t) := by
    rw [← intervalIntegral.integral_const_mul]
    have hMc : IntervalIntegrable (fun t => M - c t) volume a T :=
      intervalIntegrable_const.sub (hc_int.mono_set hsubT)
    refine intervalIntegral.integral_mono_on haT
      (IntervalIntegrable.continuousOn_mul hMc (by fun_prop))
      (hMc.const_mul _) ?_
    intro t ht
    have hdiff : 0 ≤ M - c t := sub_nonneg.2 (hc_le t ⟨le_trans ha0 ht.1, ht.2⟩)
    have hex : Real.exp (-lam * t) ≤ Real.exp (-lam * a) :=
      Real.exp_le_exp.2 (by nlinarith [ht.1])
    exact mul_le_mul_of_nonneg_right hex hdiff
  have hmass : ∫ t in a..T, (M - c t) = ∫ t in (0 : ℝ)..a, c t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc_int.mono_set hsubT),
      intervalIntegral.integral_const, smul_eq_mul]
    have hMa : (T - a) * M = 1 := by dsimp [a]; field_simp [hM.ne']; ring
    linarith
  have hsplit_exp :
      ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * c t
        = (∫ t in (0 : ℝ)..a, Real.exp (-lam * t) * c t) +
          (∫ t in a..T, Real.exp (-lam * t) * c t) := by
    have htot : IntervalIntegrable (fun t => Real.exp (-lam * t) * c t) volume 0 T :=
      IntervalIntegrable.continuousOn_mul hc_int (by fun_prop)
    rw [intervalIntegral.integral_add_adjacent_intervals
      (htot.mono_set hsub0) (htot.mono_set hsubT)]
  have hsub_exp :
      ∫ t in a..T, Real.exp (-lam * t) * (M - c t)
        = (∫ t in a..T, Real.exp (-lam * t) * M) -
          (∫ t in a..T, Real.exp (-lam * t) * c t) := by
    have h_eq : (fun t => Real.exp (-lam * t) * (M - c t))
        = (fun t => Real.exp (-lam * t) * M - Real.exp (-lam * t) * c t) := by
      funext t; ring
    have hf : IntervalIntegrable (fun t => Real.exp (-lam * t) * M) volume a T :=
      (by fun_prop : Continuous (fun t => Real.exp (-lam * t) * M)).intervalIntegrable a T
    have hg : IntervalIntegrable (fun t => Real.exp (-lam * t) * c t) volume a T :=
      IntervalIntegrable.continuousOn_mul (hc_int.mono_set hsubT) (by fun_prop)
    rw [h_eq, intervalIntegral.integral_sub hf hg]
  rw [hmass] at h2
  linarith

/--
**Laplace Worker-Capacity Upper Bound**:
For any worker active from `t0 ≥ 0` with rate `≤ 1`, its exponentially discounted work output
over `[t0, T]` is at most `e^{-λ t0} / λ`.
-/
lemma laplace_worker_output_le {lam t0 T : ℝ} (hlam : 0 < lam) (ht0 : 0 ≤ t0) (hle : t0 ≤ T)
    {r : ℝ → ℝ} (hr_int : IntervalIntegrable r volume t0 T)
    (hr_le : ∀ t ∈ Icc t0 T, r t ≤ 1) :
    ∫ t in t0..T, Real.exp (-lam * t) * r t ≤ Real.exp (-lam * t0) / lam := by
  have h1 :
      ∫ t in t0..T, Real.exp (-lam * t) * r t
        ≤ ∫ t in t0..T, Real.exp (-lam * t) := by
    refine intervalIntegral.integral_mono_on hle
      (IntervalIntegrable.continuousOn_mul hr_int (by fun_prop))
      ((by fun_prop : Continuous (fun t => Real.exp (-lam * t))).intervalIntegrable t0 T) ?_
    intro t ht
    calc Real.exp (-lam * t) * r t
        ≤ Real.exp (-lam * t) * 1 := mul_le_mul_of_nonneg_left (hr_le t ht) (Real.exp_nonneg _)
      _ = Real.exp (-lam * t) := mul_one _
  have h2 :
      ∫ t in t0..T, Real.exp (-lam * t)
        = (Real.exp (-lam * t0) - Real.exp (-lam * T)) / lam := by
    have hderiv : ∀ t ∈ uIcc t0 T,
        HasDerivAt (fun x => -Real.exp (-lam * x) / lam) (Real.exp (-lam * t)) t := by
      intro t _
      have ha : HasDerivAt (fun x => -lam * x) (-lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-lam)
      have hb := ((ha.exp).neg).div_const lam
      refine hb.congr_deriv ?_
      field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun t => Real.exp (-lam * t))).intervalIntegrable t0 T)]
    ring
  have h3 : (Real.exp (-lam * t0) - Real.exp (-lam * T)) / lam ≤ Real.exp (-lam * t0) / lam := by
    apply div_le_div_of_nonneg_right _ hlam.le
    linarith [Real.exp_nonneg (-lam * T)]
  exact le_trans h1 (h2 ▸ h3)

/-! ### 3. Superadditivity of First-Passage Depth Time & Asymptotic Lower Bounds -/

/-- The `L∞` depth of a cell `c` inside `squareGrid n` (distance to the exterior boundary, `≥ 1`). -/
def squareDepth (n : ℕ) (c : Cell) : ℤ :=
  min (min (c.1 + 1) (n - c.1)) (min (c.2 + 1) (n - c.2))

/--
Minimum time `f(H)` (infimum over all `n ≥ 2H` and all valid schedules of `squareGrid n`)
for ANY tree at `L∞` depth `≥ H` to die.
-/
noncomputable def depthFirstPassage (H : ℕ) : ℝ :=
  sInf { T : ℝ | ∃ (n : ℕ) (_ : 2 * H ≤ n) (sched : ValidSchedule (squareGrid n))
    (v : Cell) (_ : v ∈ squareGrid n), (H : ℤ) ≤ squareDepth n v ∧ sched.deathTime v ≤ T }

/-- Indicator cutting rate on the half-open interval `(a, b]`. -/
noncomputable def lbIocRate (a b t : ℝ) : ℝ :=
  if a < t ∧ t ≤ b then 1 else 0

private lemma lbIocRate_intervalIntegrable {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable (lbIocRate a b) volume 0 T := by
  have h1 : IntervalIntegrable (lbIocRate a b) volume 0 a :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 a).congr
      (fun t ht => by
        rw [Set.uIoc_of_le ha] at ht
        unfold lbIocRate
        exact (if_neg (fun hc => not_lt.2 ht.2 hc.1)).symm)
  have h2 : IntervalIntegrable (lbIocRate a b) volume a b :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b).congr
      (fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        unfold lbIocRate
        exact (if_pos ht).symm)
  have h3 : IntervalIntegrable (lbIocRate a b) volume b T :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume b T).congr
      (fun t ht => by
        rw [Set.uIoc_of_le hb] at ht
        unfold lbIocRate
        exact (if_neg (fun hc => not_le.2 ht.1 hc.2)).symm)
  exact (h1.trans h2).trans h3

private lemma lbIocRate_integral {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ t in (0 : ℝ)..T, lbIocRate a b t = b - a := by
  have h1 : IntervalIntegrable (lbIocRate a b) volume 0 a :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 a).congr
      (fun t ht => by
        rw [Set.uIoc_of_le ha] at ht
        unfold lbIocRate
        exact (if_neg (fun hc => not_lt.2 ht.2 hc.1)).symm)
  have h2 : IntervalIntegrable (lbIocRate a b) volume a b :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b).congr
      (fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        unfold lbIocRate
        exact (if_pos ht).symm)
  have h3 : IntervalIntegrable (lbIocRate a b) volume b T :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume b T).congr
      (fun t ht => by
        rw [Set.uIoc_of_le hb] at ht
        unfold lbIocRate
        exact (if_neg (fun hc => not_le.2 ht.1 hc.2)).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have i1 : ∫ t in (0 : ℝ)..a, lbIocRate a b t = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le ha (g := fun _ => (0 : ℝ))
      (fun t ht => by unfold lbIocRate; exact if_neg (fun hc => not_lt.2 ht.2.le hc.1)),
      intervalIntegral.integral_zero]
  have i2 : ∫ t in a..b, lbIocRate a b t = b - a := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => (1 : ℝ))
      (fun t ht => by unfold lbIocRate; exact if_pos ⟨ht.1, ht.2.le⟩),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have i3 : ∫ t in b..T, lbIocRate a b t = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hb (g := fun _ => (0 : ℝ))
      (fun t ht => by unfold lbIocRate; exact if_neg (fun hc => not_le.2 ht.1 hc.2)),
      intervalIntegral.integral_zero]
  rw [i1, i2, i3]
  ring

private lemma mooreAdj_south (v : Cell) : mooreAdj (v.1, v.2 - 1) v := by
  refine ⟨fun h => by have := congrArg Prod.snd h; dsimp at this; omega, ?_⟩
  show max |v.1 - v.1| |(v.2 - 1) - v.2| ≤ 1
  rw [sub_self, abs_zero, show (v.2 - 1) - v.2 = -1 by ring]
  norm_num

/-- Simple row-by-row valid schedule on `squareGrid n` with makespan at most `n`. -/
private lemma exists_row_schedule_squareGrid (n : ℕ) :
    ∃ sched : ValidSchedule (squareGrid n), makespan sched ≤ (n : ℝ) := by
  let sched : ValidSchedule (squareGrid n) :=
    { deathTime := fun c => if c ∈ squareGrid n then (c.2 : ℝ) + 1 else 0
      rate := fun u v t =>
        if v ∈ squareGrid n ∧ u = (v.1, v.2 - 1) then
          lbIocRate (v.2 : ℝ) ((v.2 : ℝ) + 1) t
        else 0
      deathTime_nonneg := fun c => by
        split_ifs with hc
        · rw [squareGrid, mem_rectGrid] at hc
          have hy : (0 : ℝ) ≤ (c.2 : ℝ) := by exact_mod_cast hc.2.1
          linarith
        · exact le_rfl
      deathTime_ext := fun c hc => if_neg hc
      rate_nonneg := fun u v t => by
        split_ifs
        · unfold lbIocRate; split_ifs <;> norm_num
        · exact le_rfl
      rate_adj := fun u v t h => by
        refine if_neg (fun hc => h ?_)
        rw [hc.2]
        exact mooreAdj_south v
      rate_before_empty := fun u v t ht => by
        split_ifs with hc
        · rcases hc with ⟨hv, rfl⟩
          unfold lbIocRate
          refine if_neg (fun h => ?_)
          by_cases hu : (v.1, v.2 - 1) ∈ squareGrid n
          · rw [if_pos hu] at ht
            dsimp at ht
            push_cast at ht
            linarith [h.1]
          · rw [if_neg hu] at ht
            rw [squareGrid, mem_rectGrid] at hv
            have hy : (0 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hv.2.1
            linarith [h.1]
        · rfl
      rate_after_death := fun u v t ht => by
        split_ifs with hc
        · rw [if_pos hc.1] at ht
          unfold lbIocRate
          exact if_neg (fun h => not_le.2 ht h.2)
        · rfl
      worker_capacity := fun u t => by
        let v₀ : Cell := (u.1, u.2 + 1)
        have hv₀ : v₀ ∈ mooreNeighbors u := by
          rw [mem_mooreNeighbors_iff]
          have h := mooreAdj_south v₀
          have heq : (v₀.1, v₀.2 - 1) = u := Prod.ext rfl (by dsimp [v₀]; omega)
          rwa [heq] at h
        rw [Finset.sum_eq_single_of_mem v₀ hv₀]
        · split_ifs
          · unfold lbIocRate; split_ifs <;> norm_num
          · norm_num
        · intro v _ hne
          refine if_neg (fun hc => hne ?_)
          rcases hc with ⟨_, huv⟩
          apply Prod.ext
          · dsimp [v₀]
            exact (congrArg Prod.fst huv).symm
          · dsimp [v₀]
            have h := congrArg Prod.snd huv
            omega
      rate_integrable := fun u v => by
        by_cases hc : v ∈ squareGrid n ∧ u = (v.1, v.2 - 1)
        · rw [if_pos hc.1]
          have hfn : (fun t =>
              if v ∈ squareGrid n ∧ u = (v.1, v.2 - 1) then
                lbIocRate (v.2 : ℝ) ((v.2 : ℝ) + 1) t
              else 0) = lbIocRate (v.2 : ℝ) ((v.2 : ℝ) + 1) := by
            funext t; exact if_pos hc
          rw [hfn]
          have hv := hc.1
          rw [squareGrid, mem_rectGrid] at hv
          exact lbIocRate_intervalIntegrable (by exact_mod_cast hv.2.1) (by linarith) le_rfl
        · have hfn : (fun t =>
              if v ∈ squareGrid n ∧ u = (v.1, v.2 - 1) then
                lbIocRate (v.2 : ℝ) ((v.2 : ℝ) + 1) t
              else 0) = fun _ => 0 := by
            funext t; exact if_neg hc
          rw [hfn]
          exact intervalIntegrable_const
      tree_completed := fun v hv => by
        rw [if_pos hv]
        let u₀ : Cell := (v.1, v.2 - 1)
        have hu₀ : u₀ ∈ mooreNeighbors v :=
          (mem_mooreNeighbors_iff v u₀).2 (mooreAdj_symm (mooreAdj_south v))
        have hfn : (fun t => ∑ u ∈ mooreNeighbors v,
            if v ∈ squareGrid n ∧ u = (v.1, v.2 - 1) then
              lbIocRate (v.2 : ℝ) ((v.2 : ℝ) + 1) t
            else 0) = lbIocRate (v.2 : ℝ) ((v.2 : ℝ) + 1) := by
          funext t
          rw [Finset.sum_eq_single_of_mem u₀ hu₀]
          · exact if_pos ⟨hv, rfl⟩
          · intro u _ hne
            exact if_neg (fun hc => hne hc.2)
        rw [hfn]
        have hv' := hv
        rw [squareGrid, mem_rectGrid] at hv'
        rw [lbIocRate_integral (by exact_mod_cast hv'.2.1) (by linarith) le_rfl]
        ring }
  refine ⟨sched, ?_⟩
  unfold makespan
  split_ifs with hne
  · refine Finset.sup'_le hne _ (fun c hc => ?_)
    dsimp [sched]
    rw [if_pos hc]
    rw [squareGrid, mem_rectGrid] at hc
    have hle : c.2 + 1 ≤ (n : ℤ) := by omega
    have hleR : ((c.2 + 1 : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast hle
    push_cast at hleR
    exact hleR
  · exact Nat.cast_nonneg n

private lemma T_square_nonneg (n : ℕ) : 0 ≤ T_square n := by
  unfold T_square optTime
  apply Real.sInf_nonneg
  rintro T ⟨sched, hT⟩
  exact le_trans (makespan_nonneg sched) hT

private lemma T_square_div_le_one (n : ℕ) : T_square n / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨sched, hM⟩ := exists_row_schedule_squareGrid n
    have hT : T_square n ≤ (n : ℝ) := optTime_le_of_schedule sched hM
    exact (div_le_one (Nat.cast_pos.2 hn)).2 hT

private lemma depthFirstPassage_bddBelow (H : ℕ) :
    BddBelow { T : ℝ | ∃ (n : ℕ) (_ : 2 * H ≤ n) (sched : ValidSchedule (squareGrid n))
      (v : Cell) (_ : v ∈ squareGrid n), (H : ℤ) ≤ squareDepth n v ∧ sched.deathTime v ≤ T } := by
  refine ⟨0, ?_⟩
  rintro T ⟨_, _, sched, v, _, _, hT⟩
  exact le_trans (sched.deathTime_nonneg v) hT

private lemma depthFirstPassage_nonempty {H : ℕ} (hH : 1 ≤ H) :
    { T : ℝ | ∃ (n : ℕ) (_ : 2 * H ≤ n) (sched : ValidSchedule (squareGrid n))
      (v : Cell) (_ : v ∈ squareGrid n), (H : ℤ) ≤ squareDepth n v ∧ sched.deathTime v ≤ T }.Nonempty := by
  obtain ⟨sched, _⟩ := exists_row_schedule_squareGrid (2 * H)
  let c : Cell := ((H : ℤ), (H : ℤ))
  have hc : c ∈ squareGrid (2 * H) := by
    rw [squareGrid, mem_rectGrid]; dsimp [c]; omega
  have hdep : (H : ℤ) ≤ squareDepth (2 * H) c := by
    unfold squareDepth; dsimp [c]; simp only [le_min_iff]; omega
  exact ⟨sched.deathTime c, 2 * H, le_rfl, sched, c, hc, hdep, le_rfl⟩

set_option maxHeartbeats 1000000
/--
**Exact Superadditivity of `depthFirstPassage` (for `H₁, H₂ ≥ 1`)**:
At the first instant `T_{H₁}` that any cell of depth `≥ H₁` dies, no cell of depth `≥ H₁ + 1`
has received any work yet (all its neighbors have depth `≥ H₁`). Shifting time by `T_{H₁}` and
restricting to the inner `(n - 2 H₁) × (n - 2 H₁)` square gives `f(H₁ + H₂) ≥ f(H₁) + f(H₂)`.

Note: the hypotheses `1 ≤ H₁` and `1 ≤ H₂` (matching `Proofs.md`, Theorem 2.5) are necessary
because `squareDepth` is at least `1` on every nonempty square, making `depthFirstPassage 0 = 1/8`
(witnessed by `T(1 × 1) = 1/8`), so `f(0) + f(0) = 1/4 > 1/8 = f(0)`.
-/
theorem depthFirstPassage_superadditive (H₁ H₂ : ℕ) (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) :
    depthFirstPassage H₁ + depthFirstPassage H₂ ≤ depthFirstPassage (H₁ + H₂) := by
  refine le_csInf (depthFirstPassage_nonempty (by omega : 1 ≤ H₁ + H₂)) ?_
  rintro T ⟨n, hn, sched, v, hv, hv_dep, hv_T⟩
  let A : Finset Cell := (squareGrid n).filter (fun c => (H₁ : ℤ) ≤ squareDepth n c)
  have hvA : v ∈ A := Finset.mem_filter.2 ⟨hv, by omega⟩
  have hA : A.Nonempty := ⟨v, hvA⟩
  let τ : ℝ := A.inf' hA sched.deathTime
  obtain ⟨v₁, hv₁A, hv₁_eq⟩ := Finset.exists_mem_eq_inf' hA sched.deathTime
  have hv₁_mem : v₁ ∈ squareGrid n := (Finset.mem_filter.1 hv₁A).1
  have hv₁_dep : (H₁ : ℤ) ≤ squareDepth n v₁ := (Finset.mem_filter.1 hv₁A).2
  have hτ0 : 0 ≤ τ := by
    change 0 ≤ A.inf' hA sched.deathTime
    rw [hv₁_eq]
    exact sched.deathTime_nonneg v₁
  have hτ_le : ∀ c ∈ squareGrid n, (H₁ : ℤ) ≤ squareDepth n c → τ ≤ sched.deathTime c :=
    fun c hc hdep => Finset.inf'_le sched.deathTime (Finset.mem_filter.2 ⟨hc, hdep⟩)
  have hf1 : depthFirstPassage H₁ ≤ τ :=
    csInf_le (depthFirstPassage_bddBelow H₁)
      ⟨n, by omega, sched, v₁, hv₁_mem, hv₁_dep, le_of_eq hv₁_eq.symm⟩
  let m : ℕ := n - 2 * H₁
  have hm_eq : m + 2 * H₁ = n := by dsimp [m]; omega
  let φ : Cell → Cell := fun c' => (c'.1 + (H₁ : ℤ), c'.2 + (H₁ : ℤ))
  have φ_inj : Function.Injective φ := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp [φ] at h1 h2
    exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)
  have φ_adj : ∀ u' v', mooreAdj (φ u') (φ v') ↔ mooreAdj u' v' := by
    intro u' v'
    constructor
    · rintro ⟨hne, hd⟩
      refine ⟨fun h => hne (by rw [h]), ?_⟩
      simpa only [φ, add_sub_add_right_eq_sub] using hd
    · rintro ⟨hne, hd⟩
      refine ⟨fun h => hne (φ_inj h), ?_⟩
      simpa only [φ, add_sub_add_right_eq_sub] using hd
  have φ_nb : ∀ c', (mooreNeighbors c').image φ = mooreNeighbors (φ c') := by
    intro c'
    ext x
    simp only [Finset.mem_image, mem_mooreNeighbors_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (φ_adj c' y).2 hy
    · intro hx
      refine ⟨(x.1 - (H₁ : ℤ), x.2 - (H₁ : ℤ)), ?_, Prod.ext (by dsimp [φ]; omega) (by dsimp [φ]; omega)⟩
      rw [← φ_adj]
      have heq : φ (x.1 - (H₁ : ℤ), x.2 - (H₁ : ℤ)) = x :=
        Prod.ext (by dsimp [φ]; omega) (by dsimp [φ]; omega)
      rwa [heq]
  have φ_mem : ∀ c', c' ∈ squareGrid m →
      φ c' ∈ squareGrid n ∧ (H₁ : ℤ) + 1 ≤ squareDepth n (φ c') := by
    intro c' hc'
    rw [squareGrid, mem_rectGrid] at hc' ⊢
    unfold squareDepth
    dsimp [φ]
    simp only [le_min_iff]
    omega
  have φ_nb_mem : ∀ c' u, c' ∈ squareGrid m → u ∈ mooreNeighbors (φ c') →
      u ∈ squareGrid n ∧ (H₁ : ℤ) ≤ squareDepth n u := by
    intro c' u hc' hu
    rw [mem_mooreNeighbors_iff] at hu
    have hx : |(φ c').1 - u.1| ≤ 1 := le_trans (le_max_left _ _) hu.2
    have hy : |(φ c').2 - u.2| ≤ 1 := le_trans (le_max_right _ _) hu.2
    rw [abs_le] at hx hy
    rw [squareGrid, mem_rectGrid] at hc' ⊢
    unfold squareDepth
    dsimp [φ] at hx hy
    simp only [le_min_iff]
    omega
  let sched' : ValidSchedule (squareGrid m) :=
    { deathTime := fun c' => if c' ∈ squareGrid m then sched.deathTime (φ c') - τ else 0
      rate := fun u' v' t =>
        if v' ∈ squareGrid m ∧ 0 ≤ t then sched.rate (φ u') (φ v') (t + τ) else 0
      deathTime_nonneg := fun c' => by
        split_ifs with hc'
        · obtain ⟨hmem, hdep⟩ := φ_mem c' hc'
          linarith [hτ_le (φ c') hmem (by omega)]
        · exact le_rfl
      deathTime_ext := fun c' hc' => if_neg hc'
      rate_nonneg := fun u' v' t => by
        split_ifs
        · exact sched.rate_nonneg _ _ _
        · exact le_rfl
      rate_adj := fun u' v' t h => by
        split_ifs
        · exact sched.rate_adj _ _ _ (fun hadj => h ((φ_adj u' v').1 hadj))
        · rfl
      rate_before_empty := fun u' v' t ht => by
        split_ifs with hc
        · by_cases hu' : u' ∈ squareGrid m
          · rw [if_pos hu'] at ht
            exact sched.rate_before_empty _ _ _ (by linarith)
          · rw [if_neg hu'] at ht
            linarith [hc.2]
        · rfl
      rate_after_death := fun u' v' t ht => by
        split_ifs with hc
        · rw [if_pos hc.1] at ht
          exact sched.rate_after_death _ _ _ (by linarith)
        · rfl
      worker_capacity := fun u' t => by
        calc ∑ v' ∈ mooreNeighbors u',
              (if v' ∈ squareGrid m ∧ 0 ≤ t then sched.rate (φ u') (φ v') (t + τ) else 0)
            ≤ ∑ v' ∈ mooreNeighbors u', sched.rate (φ u') (φ v') (t + τ) :=
              Finset.sum_le_sum (fun v' _ => by
                split_ifs
                · exact le_rfl
                · exact sched.rate_nonneg _ _ _)
          _ = ∑ w ∈ (mooreNeighbors u').image φ, sched.rate (φ u') w (t + τ) :=
              (Finset.sum_image (f := fun w => sched.rate (φ u') w (t + τ))
                (g := φ) φ_inj.injOn).symm
          _ = ∑ w ∈ mooreNeighbors (φ u'), sched.rate (φ u') w (t + τ) := by rw [φ_nb]
          _ ≤ 1 := sched.worker_capacity (φ u') (t + τ)
      rate_integrable := fun u' v' => by
        by_cases hv' : v' ∈ squareGrid m
        · rw [if_pos hv']
          obtain ⟨hmem, hdep⟩ := φ_mem v' hv'
          have hτv : τ ≤ sched.deathTime (φ v') := hτ_le (φ v') hmem (by omega)
          have hsub : uIcc τ (sched.deathTime (φ v')) ⊆ uIcc 0 (sched.deathTime (φ v')) :=
            uIcc_subset_uIcc (mem_uIcc_of_le hτ0 hτv) right_mem_uIcc
          have hshift : IntervalIntegrable (fun t => sched.rate (φ u') (φ v') (t + τ)) volume
              0 (sched.deathTime (φ v') - τ) := by
            have h := ((sched.rate_integrable (φ u') (φ v')).mono_set hsub).comp_add_right τ
            rwa [sub_self] at h
          refine hshift.congr (fun t ht => ?_)
          rw [Set.uIoc_of_le (sub_nonneg.2 hτv)] at ht
          exact (if_pos ⟨hv', ht.1.le⟩).symm
        · have hfn : (fun t =>
              if v' ∈ squareGrid m ∧ 0 ≤ t then sched.rate (φ u') (φ v') (t + τ) else 0) =
              fun _ => 0 := by
            funext t; exact if_neg (fun hc => hv' hc.1)
          rw [hfn]
          exact intervalIntegrable_const
      tree_completed := fun v' hv' => by
        rw [if_pos hv']
        obtain ⟨hmem, hdep⟩ := φ_mem v' hv'
        have hτv : τ ≤ sched.deathTime (φ v') := hτ_le (φ v') hmem (by omega)
        have hcongr : EqOn
            (fun t => ∑ u' ∈ mooreNeighbors v',
              if v' ∈ squareGrid m ∧ 0 ≤ t then sched.rate (φ u') (φ v') (t + τ) else 0)
            (fun t => ∑ u ∈ mooreNeighbors (φ v'), sched.rate u (φ v') (t + τ))
            (uIcc 0 (sched.deathTime (φ v') - τ)) := by
          intro t ht
          rw [Set.uIcc_of_le (sub_nonneg.2 hτv)] at ht
          calc ∑ u' ∈ mooreNeighbors v',
                (if v' ∈ squareGrid m ∧ 0 ≤ t then sched.rate (φ u') (φ v') (t + τ) else 0)
              = ∑ u' ∈ mooreNeighbors v', sched.rate (φ u') (φ v') (t + τ) :=
                Finset.sum_congr rfl (fun u' _ => if_pos ⟨hv', ht.1⟩)
            _ = ∑ u ∈ (mooreNeighbors v').image φ, sched.rate u (φ v') (t + τ) :=
                (Finset.sum_image (f := fun u => sched.rate u (φ v') (t + τ))
                  (g := φ) φ_inj.injOn).symm
            _ = ∑ u ∈ mooreNeighbors (φ v'), sched.rate u (φ v') (t + τ) := by rw [φ_nb]
        rw [intervalIntegral.integral_congr hcongr]
        have hcomp := intervalIntegral.integral_comp_add_right
          (f := fun s => ∑ u ∈ mooreNeighbors (φ v'), sched.rate u (φ v') s)
          (a := (0 : ℝ)) (b := sched.deathTime (φ v') - τ) τ
        rw [zero_add, sub_add_cancel] at hcomp
        rw [hcomp]
        have hsum_int : IntervalIntegrable
            (fun s => ∑ u ∈ mooreNeighbors (φ v'), sched.rate u (φ v') s)
            volume 0 (sched.deathTime (φ v')) := by
          have hfn : (fun s => ∑ u ∈ mooreNeighbors (φ v'), sched.rate u (φ v') s) =
              ∑ u ∈ mooreNeighbors (φ v'), sched.rate u (φ v') := by
            funext s; rw [Finset.sum_apply]
          rw [hfn]
          exact IntervalIntegrable.sum _ (fun u _ => sched.rate_integrable u (φ v'))
        have hτI : τ ∈ uIcc 0 (sched.deathTime (φ v')) := mem_uIcc_of_le hτ0 hτv
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hsum_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hτI))
          (hsum_int.mono_set (uIcc_subset_uIcc hτI right_mem_uIcc))
        have hzero : ∫ s in (0 : ℝ)..τ,
            (∑ u ∈ mooreNeighbors (φ v'), sched.rate u (φ v') s) = 0 := by
          rw [intervalIntegral.integral_congr_Ioo_of_le hτ0 (g := fun _ => (0 : ℝ)) ?_,
            intervalIntegral.integral_zero]
          intro s hs
          refine Finset.sum_eq_zero (fun u hu => ?_)
          obtain ⟨hum, hud⟩ := φ_nb_mem v' u hv' hu
          exact sched.rate_before_empty u (φ v') s (lt_of_lt_of_le hs.2 (hτ_le u hum hud))
        rw [hzero, zero_add, sched.tree_completed (φ v') hmem] at hsplit
        exact hsplit }
  let v' : Cell := (v.1 - (H₁ : ℤ), v.2 - (H₁ : ℤ))
  have hφv' : φ v' = v := Prod.ext (by dsimp [φ, v']; omega) (by dsimp [φ, v']; omega)
  have hv'_mem : v' ∈ squareGrid m := by
    rw [squareGrid, mem_rectGrid] at hv ⊢
    unfold squareDepth at hv_dep
    simp only [le_min_iff] at hv_dep
    dsimp [v']
    omega
  have hv'_dep : (H₂ : ℤ) ≤ squareDepth m v' := by
    unfold squareDepth at hv_dep ⊢
    simp only [le_min_iff] at hv_dep ⊢
    dsimp [v']
    omega
  have hv'_dt : sched'.deathTime v' ≤ T - τ := by
    dsimp [sched']
    rw [if_pos hv'_mem, hφv']
    linarith
  have hf2 : depthFirstPassage H₂ ≤ T - τ :=
    csInf_le (depthFirstPassage_bddBelow H₂)
      ⟨m, by omega, sched', v', hv'_mem, hv'_dep, hv'_dt⟩
  linarith

set_option maxHeartbeats 200000

/-- Every finite `n × n` square satisfies `T(n × n) ≥ f(⌊n/2⌋)` (center cell has depth `≥ ⌊n/2⌋`). -/
theorem depthFirstPassage_le_T_square (n : ℕ) (hn : 2 ≤ n) :
    depthFirstPassage (n / 2) ≤ T_square n := by
  obtain ⟨s0, _⟩ := exists_row_schedule_squareGrid n
  refine le_optTime_of_forall ⟨s0⟩ (fun sched => ?_)
  let c : Cell := (((n / 2 : ℕ) : ℤ), ((n / 2 : ℕ) : ℤ))
  have hc : c ∈ squareGrid n := by
    rw [squareGrid, mem_rectGrid]; dsimp [c]; omega
  have hdep : ((n / 2 : ℕ) : ℤ) ≤ squareDepth n c := by
    unfold squareDepth; dsimp [c]; simp only [le_min_iff]; omega
  exact csInf_le (depthFirstPassage_bddBelow (n / 2))
    ⟨n, by omega, sched, c, hc, hdep, deathTime_le_makespan sched hc⟩

private lemma lb_deathTime_ge_of_neighbors_ge {S : Finset Cell} (sched : ValidSchedule S)
    {v : Cell} (hv : v ∈ S) {t0 M : ℝ} (ht0 : 0 ≤ t0) (hM : 0 < M)
    (hnb : ∀ u ∈ mooreNeighbors v, t0 ≤ sched.deathTime u)
    (hcap : ∀ t ∈ Ioo t0 (sched.deathTime v), ∑ u ∈ mooreNeighbors v, sched.rate u v t ≤ M) :
    t0 + 1 / M ≤ sched.deathTime v := by
  have hsum_int : IntervalIntegrable
      (fun t => ∑ u ∈ mooreNeighbors v, sched.rate u v t)
      volume 0 (sched.deathTime v) := by
    have hfn : (fun t => ∑ u ∈ mooreNeighbors v, sched.rate u v t) =
        ∑ u ∈ mooreNeighbors v, sched.rate u v := by
      funext t; rw [Finset.sum_apply]
    rw [hfn]
    exact IntervalIntegrable.sum _ (fun u _ => sched.rate_integrable u v)
  have htv_ge : t0 ≤ sched.deathTime v := by
    by_contra hlt
    push_neg at hlt
    have hz : ∫ t in (0 : ℝ)..(sched.deathTime v),
        (∑ u ∈ mooreNeighbors v, sched.rate u v t) = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (sched.deathTime_nonneg v)
        (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
      intro t ht
      refine Finset.sum_eq_zero (fun u hu =>
        sched.rate_before_empty u v t (lt_of_lt_of_le (lt_trans ht.2 hlt) (hnb u hu)))
    linarith [sched.tree_completed v hv]
  have ht0I : t0 ∈ uIcc 0 (sched.deathTime v) := mem_uIcc_of_le ht0 htv_ge
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hsum_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ht0I))
    (hsum_int.mono_set (uIcc_subset_uIcc ht0I right_mem_uIcc))
  have hzero : ∫ t in (0 : ℝ)..t0, (∑ u ∈ mooreNeighbors v, sched.rate u v t) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le ht0 (g := fun _ => (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    intro t ht
    refine Finset.sum_eq_zero (fun u hu =>
      sched.rate_before_empty u v t (lt_of_lt_of_le ht.2 (hnb u hu)))
  have hbound : ∫ t in t0..(sched.deathTime v),
      (∑ u ∈ mooreNeighbors v, sched.rate u v t) ≤ (sched.deathTime v - t0) * M := by
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo htv_ge
      (hsum_int.mono_set (uIcc_subset_uIcc ht0I right_mem_uIcc))
      intervalIntegrable_const hcap
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  rw [hzero, zero_add, sched.tree_completed v hv] at hsplit
  have hprod : 1 ≤ (sched.deathTime v - t0) * M := hsplit ▸ hbound
  have hdiv : (1 / M) * M = 1 := by field_simp [hM.ne']
  nlinarith

/-- Elementary depth-induction lower bound: `T(n × n) ≥ ⌊n/2⌋ / 5 + (1/8) · 1_{n odd}`. -/
theorem depth_lower_bound (n : ℕ) :
    ((n / 2 : ℕ) : ℝ) / 5 + (if Odd n then (1 : ℝ) / 8 else 0) ≤ T_square n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hno : ¬ Odd (0 : ℕ) := by rintro ⟨k, hk⟩; omega
    simp only [Nat.zero_div, Nat.cast_zero, zero_div, if_neg hno, add_zero]
    exact T_square_nonneg 0
  · obtain ⟨s0, _⟩ := exists_row_schedule_squareGrid n
    refine le_optTime_of_forall ⟨s0⟩ (fun sched => ?_)
    have hlayer : ∀ k : ℕ, k ≤ n / 2 → ∀ c ∈ squareGrid n,
        (k : ℤ) ≤ squareDepth n c → (k : ℝ) / 5 ≤ sched.deathTime c := by
      intro k
      induction k with
      | zero =>
        intro _ c _ _
        simp only [Nat.cast_zero, zero_div]
        exact sched.deathTime_nonneg c
      | succ k ih =>
        intro hk
        let L : Finset Cell :=
          (squareGrid n).filter (fun c => ((k + 1 : ℕ) : ℤ) ≤ squareDepth n c)
        intro c hc hc_dep
        have hcL : c ∈ L := Finset.mem_filter.2 ⟨hc, hc_dep⟩
        have hL : L.Nonempty := ⟨c, hcL⟩
        obtain ⟨v, hvL, hv_eq⟩ := Finset.exists_mem_eq_inf' hL sched.deathTime
        have hv_mem : v ∈ squareGrid n := (Finset.mem_filter.1 hvL).1
        have hv_dep : ((k + 1 : ℕ) : ℤ) ≤ squareDepth n v := (Finset.mem_filter.1 hvL).2
        have hv_min : ∀ w ∈ L, sched.deathTime v ≤ sched.deathTime w := fun w hw => by
          rw [← hv_eq]; exact Finset.inf'_le sched.deathTime hw
        have hv_bounds : (k : ℤ) ≤ v.1 ∧ v.1 ≤ (n : ℤ) - 1 - k ∧
            (k : ℤ) ≤ v.2 ∧ v.2 ≤ (n : ℤ) - 1 - k := by
          unfold squareDepth at hv_dep
          simp only [le_min_iff] at hv_dep
          omega
        let dx : ℤ := if v.1 = (k : ℤ) then 1 else -1
        let dy : ℤ := if v.2 = (k : ℤ) then 1 else -1
        have hdx_abs : |dx| = 1 := by dsimp [dx]; split_ifs <;> norm_num
        have hdy_abs : |dy| = 1 := by dsimp [dy]; split_ifs <;> norm_num
        have hdx_ne : dx ≠ 0 := by dsimp [dx]; split_ifs <;> norm_num
        have hdy_ne : dy ≠ 0 := by dsimp [dy]; split_ifs <;> norm_num
        have hdx_in : (k : ℤ) ≤ v.1 + dx ∧ v.1 + dx ≤ (n : ℤ) - 1 - k := by
          dsimp [dx]; split_ifs <;> omega
        have hdy_in : (k : ℤ) ≤ v.2 + dy ∧ v.2 + dy ≤ (n : ℤ) - 1 - k := by
          dsimp [dy]; split_ifs <;> omega
        let p₁ : Cell := (v.1 + dx, v.2)
        let p₂ : Cell := (v.1, v.2 + dy)
        let p₃ : Cell := (v.1 + dx, v.2 + dy)
        have hmemL : ∀ w : Cell,
            (k : ℤ) ≤ w.1 ∧ w.1 ≤ (n : ℤ) - 1 - k ∧
            (k : ℤ) ≤ w.2 ∧ w.2 ≤ (n : ℤ) - 1 - k → w ∈ L := by
          intro w hw
          refine Finset.mem_filter.2 ⟨?_, ?_⟩
          · rw [squareGrid, mem_rectGrid]; omega
          · unfold squareDepth; simp only [le_min_iff]; omega
        have hp₁L : p₁ ∈ L := hmemL p₁ ⟨hdx_in.1, hdx_in.2, hv_bounds.2.2.1, hv_bounds.2.2.2⟩
        have hp₂L : p₂ ∈ L := hmemL p₂ ⟨hv_bounds.1, hv_bounds.2.1, hdy_in.1, hdy_in.2⟩
        have hp₃L : p₃ ∈ L := hmemL p₃ ⟨hdx_in.1, hdx_in.2, hdy_in.1, hdy_in.2⟩
        have hp₁_nb : p₁ ∈ mooreNeighbors v := by
          rw [mem_mooreNeighbors_iff]
          refine ⟨fun h => hdx_ne (by have := congrArg Prod.fst h; dsimp [p₁] at this; omega), ?_⟩
          show max |v.1 - (v.1 + dx)| |v.2 - v.2| ≤ 1
          rw [show v.1 - (v.1 + dx) = -dx by ring, abs_neg, hdx_abs, sub_self, abs_zero]
          norm_num
        have hp₂_nb : p₂ ∈ mooreNeighbors v := by
          rw [mem_mooreNeighbors_iff]
          refine ⟨fun h => hdy_ne (by have := congrArg Prod.snd h; dsimp [p₂] at this; omega), ?_⟩
          show max |v.1 - v.1| |v.2 - (v.2 + dy)| ≤ 1
          rw [show v.2 - (v.2 + dy) = -dy by ring, abs_neg, hdy_abs, sub_self, abs_zero]
          norm_num
        have hp₃_nb : p₃ ∈ mooreNeighbors v := by
          rw [mem_mooreNeighbors_iff]
          refine ⟨fun h => hdx_ne (by have := congrArg Prod.fst h; dsimp [p₃] at this; omega), ?_⟩
          show max |v.1 - (v.1 + dx)| |v.2 - (v.2 + dy)| ≤ 1
          rw [show v.1 - (v.1 + dx) = -dx by ring, show v.2 - (v.2 + dy) = -dy by ring,
            abs_neg, abs_neg, hdx_abs, hdy_abs]
          norm_num
        have h12 : p₁ ≠ p₂ := fun h => hdx_ne (by have := congrArg Prod.fst h; dsimp [p₁, p₂] at this; omega)
        have h13 : p₁ ≠ p₃ := fun h => hdy_ne (by have := congrArg Prod.snd h; dsimp [p₁, p₃] at this; omega)
        have h23 : p₂ ≠ p₃ := fun h => hdx_ne (by have := congrArg Prod.fst h; dsimp [p₂, p₃] at this; omega)
        let P : Finset Cell := {p₁, p₂, p₃}
        have hPsub : P ⊆ mooreNeighbors v := by
          intro w hw
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hPcard : P.card = 3 := by
          have ha : p₁ ∉ ({p₂, p₃} : Finset Cell) := by simp [h12, h13]
          have hb : p₂ ∉ ({p₃} : Finset Cell) := by simp [h23]
          dsimp [P]
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
            Finset.card_singleton]
        have hdiff_card : (mooreNeighbors v \ P).card = 5 := by
          have hinter : mooreNeighbors v ∩ P = P := by
            ext w; simp only [Finset.mem_inter, and_iff_right_iff_imp]
            exact fun hw => hPsub hw
          have h := Finset.card_sdiff_add_card_inter (mooreNeighbors v) P
          rw [hinter, hPcard, card_mooreNeighbors] at h
          omega
        have hnb_ge : ∀ u ∈ mooreNeighbors v, (k : ℝ) / 5 ≤ sched.deathTime u := by
          intro u hu
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp only [Nat.cast_zero, zero_div]; exact sched.deathTime_nonneg u
          · rw [mem_mooreNeighbors_iff] at hu
            have hx : |v.1 - u.1| ≤ 1 := le_trans (le_max_left _ _) hu.2
            have hy : |v.2 - u.2| ≤ 1 := le_trans (le_max_right _ _) hu.2
            rw [abs_le] at hx hy
            have hu_mem : u ∈ squareGrid n := by rw [squareGrid, mem_rectGrid]; omega
            have hu_dep : (k : ℤ) ≤ squareDepth n u := by
              unfold squareDepth; simp only [le_min_iff]; omega
            exact ih (by omega) u hu_mem hu_dep
        have hv_step : (k : ℝ) / 5 + 1 / 5 ≤ sched.deathTime v := by
          refine lb_deathTime_ge_of_neighbors_ge sched hv_mem
            (div_nonneg (Nat.cast_nonneg k) (by norm_num)) (by norm_num) hnb_ge ?_
          intro t ht
          have hsub_sum : ∑ u ∈ mooreNeighbors v, sched.rate u v t =
              ∑ u ∈ mooreNeighbors v \ P, sched.rate u v t := by
            symm
            refine Finset.sum_subset (fun w hw => (Finset.mem_sdiff.1 hw).1) (fun w hw hnot => ?_)
            have hwP : w ∈ P := by
              by_contra hnp
              exact hnot (Finset.mem_sdiff.2 ⟨hw, hnp⟩)
            have hwL : w ∈ L := by
              simp only [P, Finset.mem_insert, Finset.mem_singleton] at hwP
              rcases hwP with rfl | rfl | rfl <;> assumption
            exact sched.rate_before_empty w v t (lt_of_lt_of_le ht.2 (hv_min w hwL))
          rw [hsub_sum]
          calc ∑ u ∈ mooreNeighbors v \ P, sched.rate u v t
              ≤ ∑ _u ∈ mooreNeighbors v \ P, (1 : ℝ) :=
                Finset.sum_le_sum (fun u hu =>
                  rate_le_one_of_mem_mooreNeighbors sched t (Finset.mem_sdiff.1 hu).1)
            _ = 5 := by
                rw [Finset.sum_const, hdiff_card, nsmul_eq_mul, mul_one]; norm_num
        have hcast : ((k + 1 : ℕ) : ℝ) / 5 = (k : ℝ) / 5 + 1 / 5 := by push_cast; ring
        linarith [hv_min c hcL]
    by_cases hodd : Odd n
    · rw [if_pos hodd]
      rcases hodd with ⟨m, hm⟩
      have hdiv : n / 2 = m := by omega
      rw [hdiv]
      let c : Cell := ((m : ℤ), (m : ℤ))
      have hc : c ∈ squareGrid n := by rw [squareGrid, mem_rectGrid]; dsimp [c]; omega
      have hnb_ge : ∀ u ∈ mooreNeighbors c, (m : ℝ) / 5 ≤ sched.deathTime u := by
        intro u hu
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp only [Nat.cast_zero, zero_div]; exact sched.deathTime_nonneg u
        · rw [mem_mooreNeighbors_iff] at hu
          have hx : |c.1 - u.1| ≤ 1 := le_trans (le_max_left _ _) hu.2
          have hy : |c.2 - u.2| ≤ 1 := le_trans (le_max_right _ _) hu.2
          rw [abs_le] at hx hy
          dsimp [c] at hx hy
          have hu_mem : u ∈ squareGrid n := by rw [squareGrid, mem_rectGrid]; omega
          have hu_dep : (m : ℤ) ≤ squareDepth n u := by
            unfold squareDepth; simp only [le_min_iff]; omega
          exact hlayer m (by omega) u hu_mem hu_dep
      have hct := lb_deathTime_ge_of_neighbors_ge sched hc
        (div_nonneg (Nat.cast_nonneg m) (by norm_num)) (by norm_num : (0 : ℝ) < 8)
        hnb_ge (fun t _ => sum_rate_le_eight sched c t)
      exact le_trans hct (deathTime_le_makespan sched hc)
    · rw [if_neg hodd, add_zero]
      let c : Cell := (((n / 2 : ℕ) : ℤ), ((n / 2 : ℕ) : ℤ))
      have hc : c ∈ squareGrid n := by rw [squareGrid, mem_rectGrid]; dsimp [c]; omega
      have hdep : ((n / 2 : ℕ) : ℤ) ≤ squareDepth n c := by
        unfold squareDepth; dsimp [c]; simp only [le_min_iff]; omega
      exact le_trans (hlayer (n / 2) le_rfl c hc hdep) (deathTime_le_makespan sched hc)

/-! ### 4. Proof of the Laplace–Bathtub Asymptotic Lower Bound -/

private lemma lb_anti_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hfc hff'
    have h1 : (f b - f a) / (b - a) ≤ 0 := hslope ▸ hneg c hc
    have hba : 0 < b - a := sub_pos.2 hlt
    have heq : (f b - f a) / (b - a) * (b - a) = f b - f a := by field_simp [hba.ne']
    nlinarith

private lemma lb_mono_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hfc hff'
    have h1 : 0 ≤ (f b - f a) / (b - a) := hslope ▸ hpos c hc
    have hba : 0 < b - a := sub_pos.2 hlt
    have heq : (f b - f a) / (b - a) * (b - a) = f b - f a := by field_simp [hba.ne']
    nlinarith

private lemma lb_exp_one_bounds :
    (271 : ℝ) / 100 < Real.exp 1 ∧ Real.exp 1 < 272 / 100 :=
  ⟨lt_trans (by norm_num) Real.exp_one_gt_d9, lt_trans Real.exp_one_lt_d9 (by norm_num)⟩

private lemma lb_log_three_exp_sub_one_at_one :
    (8 : ℝ) / 5 < Real.log (3 * (Real.exp 1 - 1)) := by
  obtain ⟨he_lo, he_hi⟩ := lb_exp_one_bounds
  set e : ℝ := Real.exp 1
  set u : ℝ := 3 * (e - 1)
  have hu_lo : (513 : ℝ) / 100 < u := by linarith
  have he2 : e ^ 2 < 74 / 10 := by nlinarith
  have he4 : e ^ 4 < 55 := by
    have h4 : e ^ 4 = (e ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg e]
  have he8 : e ^ 8 < 3025 := by
    have h8 : e ^ 8 = (e ^ 4) ^ 2 := by ring
    have h4nn : 0 ≤ e ^ 4 := by positivity
    nlinarith
  have hu2 : (26 : ℝ) < u ^ 2 := by nlinarith
  have hu4 : (676 : ℝ) < u ^ 4 := by
    have h4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
    nlinarith
  have hu5 : (3380 : ℝ) < u ^ 5 := by
    have h5 : u ^ 5 = u ^ 4 * u := by ring
    nlinarith
  have hexp8 : Real.exp 8 = e ^ 8 := by
    have h2 : Real.exp 2 = e ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    have h4 : Real.exp 4 = e ^ 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add, h2]; ring
    rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add, h4]; ring
  have hlt : Real.exp 8 < u ^ 5 := by linarith
  have hlog := Real.log_lt_log (Real.exp_pos 8) hlt
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma lb_g_le_g_one_of_exp_le {x : ℝ} (hx : 0 < x)
    (hpos : 1 < 3 * (Real.exp x - 1)) (hle : Real.exp x ≤ 3 / 2) :
    Real.log (3 * (Real.exp x - 1)) / (6 * x) ≤ Real.log (3 * (Real.exp 1 - 1)) / 6 := by
  have h1 : 3 * (Real.exp x - 1) ≤ Real.exp x := by linarith
  have h2 : Real.log (3 * (Real.exp x - 1)) ≤ x := by
    calc Real.log (3 * (Real.exp x - 1))
        ≤ Real.log (Real.exp x) := (Real.log_le_log_iff (by linarith) (Real.exp_pos x)).2 h1
      _ = x := Real.log_exp x
  have h3 : Real.log (3 * (Real.exp x - 1)) / (6 * x) ≤ 1 / 6 := by
    have hx6 : 0 < 6 * x := by linarith
    have heq : (Real.log (3 * (Real.exp x - 1)) / (6 * x)) * (6 * x) =
        Real.log (3 * (Real.exp x - 1)) := by field_simp [hx6.ne']
    nlinarith
  linarith [lb_log_three_exp_sub_one_at_one]

private lemma lb_g_le_g_one_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log (3 * (Real.exp x - 1)) / (6 * x) ≤ Real.log (3 * (Real.exp 1 - 1)) / 6 := by
  let p : ℝ → ℝ := fun t =>
    t * Real.exp t / (Real.exp t - 1) - Real.log (3 * (Real.exp t - 1))
  have hp_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt p (-t * Real.exp t / (Real.exp t - 1) ^ 2) t := by
    intro t ht
    have hgt : 0 < Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have hne : Real.exp t - 1 ≠ 0 := hgt.ne'
    have hne3 : 3 * (Real.exp t - 1) ≠ 0 := by linarith
    have hexp : HasDerivAt Real.exp (Real.exp t) t := by
      simpa using (hasDerivAt_id t).exp
    have h1 : HasDerivAt (fun y => y * Real.exp y) (1 * Real.exp t + t * Real.exp t) t :=
      (hasDerivAt_id t).mul hexp
    have h2 : HasDerivAt (fun y => Real.exp y - 1) (Real.exp t) t :=
      (hexp.sub (hasDerivAt_const t 1)).congr_deriv (by ring)
    have h3 := h1.div h2 hne
    have h4 : HasDerivAt (fun y => 3 * (Real.exp y - 1)) (3 * Real.exp t) t := h2.const_mul 3
    have h5 := h4.log hne3
    exact (h3.sub h5).congr_deriv (by field_simp [hne]; ring)
  have hp1 : p 1 < 0 := by
    obtain ⟨he_lo, _⟩ := lb_exp_one_bounds
    have hden : 0 < Real.exp 1 - 1 := by linarith
    have heq : (Real.exp 1 / (Real.exp 1 - 1)) * (Real.exp 1 - 1) = Real.exp 1 := by
      field_simp [hden.ne']
    have hrat : Real.exp 1 / (Real.exp 1 - 1) < 8 / 5 := by nlinarith
    dsimp [p]
    rw [one_mul]
    linarith [lb_log_three_exp_sub_one_at_one]
  have hp_nonpos : ∀ t : ℝ, 1 ≤ t → p t ≤ 0 := by
    intro t ht
    have hle := lb_anti_of_hasDerivAt_nonpos ht
      (fun y hy => (hp_deriv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy => hp_deriv y (by linarith [hy.1]))
      (fun y hy => by
        have hgt : 0 < Real.exp y - 1 := by linarith [Real.add_one_le_exp y, hy.1]
        have hsq : 0 < (Real.exp y - 1) ^ 2 := by positivity
        have heq : (-y * Real.exp y / (Real.exp y - 1) ^ 2) * (Real.exp y - 1) ^ 2 =
            -y * Real.exp y := by field_simp [hsq.ne']
        nlinarith [hy.1, Real.exp_pos y])
    linarith
  let g : ℝ → ℝ := fun t => Real.log (3 * (Real.exp t - 1)) / (6 * t)
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (p t / (6 * t ^ 2)) t := by
    intro t ht
    have hgt : 0 < Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have hne : Real.exp t - 1 ≠ 0 := hgt.ne'
    have hne3 : 3 * (Real.exp t - 1) ≠ 0 := by linarith
    have hexp : HasDerivAt Real.exp (Real.exp t) t := by
      simpa using (hasDerivAt_id t).exp
    have h2 : HasDerivAt (fun y => Real.exp y - 1) (Real.exp t) t :=
      (hexp.sub (hasDerivAt_const t 1)).congr_deriv (by ring)
    have hnum := (h2.const_mul 3).log hne3
    have hden : HasDerivAt (fun y => 6 * y) 6 t :=
      ((hasDerivAt_id t).const_mul 6).congr_deriv (by ring)
    exact (hnum.div hden (by linarith)).congr_deriv (by
      dsimp [p]; field_simp [ht.ne', hne])
  have hres := lb_anti_of_hasDerivAt_nonpos hx
    (fun y hy => (hg_deriv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy => hg_deriv y (by linarith [hy.1]))
    (fun y hy => by
      have hsq : 0 < 6 * y ^ 2 := by nlinarith [hy.1]
      exact div_nonpos_of_nonpos_of_nonneg (hp_nonpos y hy.1.le) hsq.le)
  dsimp [g] at hres
  rwa [mul_one] at hres

/-- Normalized bathtub penalty kernel `φ(t) = max(0, log t - 1 + 1/t)` for `t > 0`. -/
noncomputable def lbPhi (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else Real.log t - 1 + 1 / t

private lemma lb_phi_le_sq_of_le_exp {K : ℝ} (hK1 : 1 ≤ K) (hKe : K ≤ Real.exp 1) :
    Real.log K - 1 + 1 / K ≤ (1 - 1 / K) ^ 2 := by
  let q : ℝ → ℝ := fun u => (1 - u) * (1 - u) + (1 - u) + Real.log u
  have hq_deriv : ∀ u : ℝ, 0 < u → HasDerivAt q ((2 * u - 1) * (u - 1) / u) u := by
    intro u hu
    have h1 : HasDerivAt (fun y => 1 - y) (-1) u :=
      ((hasDerivAt_const u 1).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hsq := h1.mul h1
    have hlog := Real.hasDerivAt_log hu.ne'
    exact ((hsq.add h1).add hlog).congr_deriv (by field_simp [hu.ne']; ring)
  obtain ⟨he_lo, _⟩ := lb_exp_one_bounds
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have heinv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.2 he_pos
  have heinv_mul : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ he_pos.ne'
  have hq_einv : 0 ≤ q (Real.exp 1)⁻¹ := by
    dsimp [q]
    rw [Real.log_inv, Real.log_exp]
    have hident :
        (1 - (Real.exp 1)⁻¹) * (1 - (Real.exp 1)⁻¹) + (1 - (Real.exp 1)⁻¹) + -1 =
          (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / Real.exp 1 ^ 2 := by
      field_simp [he_pos.ne']; ring
    rw [hident]
    exact div_nonneg (by nlinarith) (sq_nonneg _)
  have hq_one : q 1 = 0 := by dsimp [q]; rw [Real.log_one]; norm_num
  have hq_nn : ∀ u : ℝ, (Real.exp 1)⁻¹ ≤ u → u ≤ 1 → 0 ≤ q u := by
    intro u hu1 hu2
    by_cases hhalf : u ≤ 1 / 2
    · have hm := lb_mono_of_hasDerivAt_nonneg hu1
        (fun y hy => (hq_deriv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy => hq_deriv y (by linarith [hy.1]))
        (fun y hy => by
          have hy_pos : 0 < y := by linarith [hy.1]
          have heq : ((2 * y - 1) * (y - 1) / y) * y = (2 * y - 1) * (y - 1) := by
            field_simp [hy_pos.ne']
          nlinarith [hy.2, hhalf])
      linarith
    · have hm := lb_anti_of_hasDerivAt_nonpos hu2
        (fun y hy => (hq_deriv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy => hq_deriv y (by linarith [hy.1]))
        (fun y hy => by
          have hy_pos : 0 < y := by linarith [hy.1]
          have heq : ((2 * y - 1) * (y - 1) / y) * y = (2 * y - 1) * (y - 1) := by
            field_simp [hy_pos.ne']
          nlinarith [hy.1, hy.2, hhalf])
      linarith
  have hK_pos : 0 < K := by linarith
  have hKinv_mul : K⁻¹ * K = 1 := inv_mul_cancel₀ hK_pos.ne'
  have hKinv_pos : 0 < K⁻¹ := inv_pos.2 hK_pos
  have hlo : (Real.exp 1)⁻¹ ≤ K⁻¹ := by nlinarith
  have hhi : K⁻¹ ≤ 1 := by nlinarith
  have h := hq_nn K⁻¹ hlo hhi
  dsimp [q] at h
  rw [Real.log_inv] at h
  rw [one_div, sq]
  linarith

set_option maxHeartbeats 1000000
private lemma lb_phi_secant {K t : ℝ} (hK1 : 1 < K) (hKe : K ≤ Real.exp 1) (ht : t ≤ K) :
    lbPhi t ≤ ((Real.log K - 1 + 1 / K) / (K - 1)) * max 0 (t - 1) := by
  by_cases ht1 : t ≤ 1
  · unfold lbPhi
    rw [if_pos ht1, max_eq_left (by linarith : t - 1 ≤ 0), mul_zero]
  · push_neg at ht1
    rcases eq_or_lt_of_le ht with heq | htK
    · subst t
      unfold lbPhi
      rw [if_neg (not_le.2 hK1), max_eq_right (by linarith : 0 ≤ K - 1)]
      have hne : K - 1 ≠ 0 := by linarith
      rw [div_mul_cancel₀ _ hne]
    · unfold lbPhi
      rw [if_neg (not_le.2 ht1), max_eq_right (by linarith : 0 ≤ t - 1)]
      let cK : ℝ := Real.log K - 1 + 1 / K
      let f : ℝ → ℝ := fun y => cK * (y - 1) - (K - 1) * (Real.log y - 1 + y⁻¹)
      let f' : ℝ → ℝ := fun y => cK - (K - 1) * ((y - 1) / y ^ 2)
      have hf_deriv : ∀ y : ℝ, 0 < y → HasDerivAt f (f' y) y := by
        intro y hy
        have h1 : HasDerivAt (fun z => cK * (z - 1)) cK y :=
          (((hasDerivAt_id y).sub (hasDerivAt_const y 1)).const_mul cK).congr_deriv (by ring)
        have h2 : HasDerivAt (fun z => Real.log z - 1 + z⁻¹) (y⁻¹ + -(y ^ 2)⁻¹) y :=
          (((Real.hasDerivAt_log hy.ne').sub (hasDerivAt_const y 1)).congr_deriv (by ring)).add
            (hasDerivAt_inv hy.ne')
        exact (h1.sub (h2.const_mul (K - 1))).congr_deriv (by
          dsimp [f']; field_simp [hy.ne']; ring)
      have hf1 : f 1 = 0 := by dsimp [f]; rw [Real.log_one, inv_one]; ring
      have hfK : f K = 0 := by dsimp [f, cK]; rw [one_div]; ring
      have hf'K : f' K ≤ 0 := by
        have hsq := lb_phi_le_sq_of_le_exp hK1.le hKe
        have hK_pos : 0 < K := by linarith
        have heq : (K - 1) * ((K - 1) / K ^ 2) = (1 - 1 / K) ^ 2 := by
          field_simp [hK_pos.ne']
        dsimp [f', cK]
        linarith
      have hf'_diff : ∀ y₁ y₂ : ℝ, 0 < y₁ → 0 < y₂ →
          f' y₁ - f' y₂ =
            (K - 1) * (y₂ - y₁) * (1 - (y₁ - 1) * (y₂ - 1)) / (y₁ ^ 2 * y₂ ^ 2) := by
        intro y₁ y₂ hy₁ hy₂
        dsimp [f']
        field_simp [hy₁.ne', hy₂.ne']
        ring
      have hft : 0 ≤ f t := by
        by_contra hneg
        push_neg at hneg
        obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' ht1
          (fun y hy => (hf_deriv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
          (fun y hy => hf_deriv y (by linarith [hy.1]))
        obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' htK
          (fun y hy => (hf_deriv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
          (fun y hy => hf_deriv y (by linarith [hy.1]))
        have hfc₁ : f' c₁ < 0 := by
          rw [hs₁, hf1, sub_zero]
          have hd : 0 < t - 1 := by linarith
          have heq : (f t / (t - 1)) * (t - 1) = f t := by field_simp [hd.ne']
          nlinarith
        have hfc₂ : 0 < f' c₂ := by
          rw [hs₂, hfK, zero_sub]
          have hd : 0 < K - t := by linarith
          have heq : (-f t / (K - t)) * (K - t) = -f t := by field_simp [hd.ne']
          nlinarith
        by_cases hc₂2 : c₂ ≤ 2
        · have hd := hf'_diff c₁ c₂ (by linarith [hc₁.1]) (by linarith [hc₂.1])
          have hden : 0 < c₁ ^ 2 * c₂ ^ 2 :=
            mul_pos (sq_pos_of_pos (by linarith [hc₁.1])) (sq_pos_of_pos (by linarith [hc₂.1]))
          have hnum : 0 ≤ (K - 1) * (c₂ - c₁) * (1 - (c₁ - 1) * (c₂ - 1)) := by
            have h12 : (c₁ - 1) * (c₂ - 1) ≤ 1 := by nlinarith [hc₁.1, hc₁.2, hc₂.1, hc₂2]
            have hpos1 : 0 < (K - 1) * (c₂ - c₁) := by nlinarith [hc₁.2, hc₂.1, hK1]
            nlinarith
          have hge : 0 ≤ f' c₁ - f' c₂ := hd ▸ div_nonneg hnum hden.le
          linarith
        · push_neg at hc₂2
          have hd := hf'_diff c₂ K (by linarith [hc₂.1]) (by linarith)
          have hden : 0 < c₂ ^ 2 * K ^ 2 := by positivity
          have hnum : (K - 1) * (K - c₂) * (1 - (c₂ - 1) * (K - 1)) ≤ 0 := by
            have h2K : 1 ≤ (c₂ - 1) * (K - 1) := by nlinarith [hc₂2, hc₂.2]
            have hpos1 : 0 < (K - 1) * (K - c₂) := by nlinarith [hc₂.2, hK1]
            nlinarith
          have heq : ((K - 1) * (K - c₂) * (1 - (c₂ - 1) * (K - 1)) / (c₂ ^ 2 * K ^ 2)) *
              (c₂ ^ 2 * K ^ 2) = (K - 1) * (K - c₂) * (1 - (c₂ - 1) * (K - 1)) := by
            field_simp [hden.ne']
          have hle : f' c₂ - f' K ≤ 0 := by nlinarith [hd]
          linarith
      dsimp [f, cK] at hft
      simp only [one_div] at hft ⊢
      have hKsub : 0 < K - 1 := by linarith
      have heq : ((Real.log K - 1 + K⁻¹) / (K - 1) * (t - 1)) * (K - 1) =
          (Real.log K - 1 + K⁻¹) * (t - 1) := by field_simp [hKsub.ne']
      nlinarith

set_option maxHeartbeats 200000

/-- Single-edge Lagrangian bathtub penalty for weight ratio `q = w(v) / w(u)`. -/
noncomputable def lbBathtubPenalty (lam mu q : ℝ) : ℝ :=
  if q ≤ 1 / mu then 0 else (mu * Real.log (mu * q) - mu + 1 / q) / lam

private lemma lbBathtubPenalty_eq_phi {lam mu q : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq : 0 < q) :
    lbBathtubPenalty lam mu q = (mu / lam) * lbPhi (mu * q) := by
  have hiff : q ≤ 1 / mu ↔ mu * q ≤ 1 := by
    have heq : mu * (1 / mu) = 1 := by field_simp [hmu.ne']
    constructor <;> intro h <;> nlinarith
  unfold lbBathtubPenalty lbPhi
  by_cases h : q ≤ 1 / mu
  · rw [if_pos h, if_pos (hiff.1 h), mul_zero]
  · rw [if_neg h, if_neg (fun hm => h (hiff.2 hm))]
    field_simp [hlam.ne', hmu.ne', hq.ne']

/-- Forward-time single-edge bathtub inequality (avoids time-reversal substitution). -/
private lemma lb_single_bathtub_fwd {lam mu q T : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq : 0 < q) (hT : 0 ≤ T)
    {r : ℝ → ℝ} (hr_int : IntervalIntegrable r volume 0 T)
    (hr_nn : ∀ t ∈ Icc 0 T, 0 ≤ r t)
    (hr_le : ∀ t ∈ Icc 0 T, r t ≤ 1) :
    mu * Real.exp (-lam * T) * (∫ t in (0 : ℝ)..T, r t) -
        Real.exp (-lam * T) * lbBathtubPenalty lam mu q ≤
      (1 / q) * ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * r t := by
  let h : ℝ → ℝ := fun t => mu * Real.exp (-lam * T) - (1 / q) * Real.exp (-lam * t)
  have hcont : Continuous h := by fun_prop
  have hhr_eq : (fun t => h t * r t) =
      (fun t => (mu * Real.exp (-lam * T)) * r t - (1 / q) * (Real.exp (-lam * t) * r t)) := by
    funext t; dsimp [h]; ring
  have h1_int : IntervalIntegrable (fun t => (mu * Real.exp (-lam * T)) * r t) volume 0 T :=
    hr_int.const_mul _
  have h2_int : IntervalIntegrable (fun t => (1 / q) * (Real.exp (-lam * t) * r t)) volume 0 T :=
    (IntervalIntegrable.continuousOn_mul hr_int (by fun_prop)).const_mul _
  have hhr_int : IntervalIntegrable (fun t => h t * r t) volume 0 T :=
    hhr_eq ▸ h1_int.sub h2_int
  have hsub_eq : ∫ t in (0 : ℝ)..T, h t * r t =
      mu * Real.exp (-lam * T) * (∫ t in (0 : ℝ)..T, r t) -
        (1 / q) * ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * r t := by
    rw [hhr_eq, intervalIntegral.integral_sub h1_int h2_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  suffices hmain : ∫ t in (0 : ℝ)..T, h t * r t ≤ Real.exp (-lam * T) * lbBathtubPenalty lam mu q by
    linarith
  by_cases hqm : q ≤ 1 / mu
  · unfold lbBathtubPenalty
    rw [if_pos hqm, mul_zero]
    have hmu_le : mu ≤ 1 / q := by
      have e1 : mu * (1 / mu) = 1 := by field_simp [hmu.ne']
      have e2 : q * (1 / q) = 1 := by field_simp [hq.ne']
      nlinarith
    calc ∫ t in (0 : ℝ)..T, h t * r t
        ≤ ∫ _t in (0 : ℝ)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_mono_on hT hhr_int intervalIntegrable_const ?_
          intro t ht
          have hex : Real.exp (-lam * T) ≤ Real.exp (-lam * t) :=
            Real.exp_le_exp.2 (by nlinarith [ht.2])
          have hht : h t ≤ 0 := by
            dsimp [h]
            nlinarith [Real.exp_pos (-lam * T)]
          exact mul_nonpos_of_nonpos_of_nonneg hht (hr_nn t ht)
      _ = 0 := intervalIntegral.integral_zero
  · unfold lbBathtubPenalty
    rw [if_neg hqm]
    have hmq_gt : 1 < mu * q := by
      have e1 : mu * (1 / mu) = 1 := by field_simp [hmu.ne']
      nlinarith
    let s₀ : ℝ := Real.log (mu * q) / lam
    have hs₀_pos : 0 < s₀ := div_pos (Real.log_pos hmq_gt) hlam
    let t₀ : ℝ := T - s₀
    have ht₀_le : t₀ ≤ T := by dsimp [t₀]; linarith
    have hexp_t₀ : Real.exp (-lam * t₀) = mu * q * Real.exp (-lam * T) := by
      have e : -lam * t₀ = Real.log (mu * q) + (-lam * T) := by
        dsimp [t₀, s₀]; field_simp [hlam.ne']; ring
      rw [e, Real.exp_add, Real.exp_log (mul_pos hmu hq)]
    have hh_neg : ∀ t : ℝ, t ≤ t₀ → h t ≤ 0 := by
      intro t ht
      have hex : Real.exp (-lam * t₀) ≤ Real.exp (-lam * t) :=
        Real.exp_le_exp.2 (by nlinarith)
      rw [hexp_t₀] at hex
      dsimp [h]
      have eq1 : (1 / q) * (mu * q * Real.exp (-lam * T)) = mu * Real.exp (-lam * T) := by
        field_simp [hq.ne']
      have hqinv : 0 ≤ 1 / q := div_nonneg zero_le_one hq.le
      nlinarith
    have hh_pos : ∀ t : ℝ, t₀ ≤ t → 0 ≤ h t := by
      intro t ht
      have hex : Real.exp (-lam * t) ≤ Real.exp (-lam * t₀) :=
        Real.exp_le_exp.2 (by nlinarith)
      rw [hexp_t₀] at hex
      dsimp [h]
      have eq1 : (1 / q) * (mu * q * Real.exp (-lam * T)) = mu * Real.exp (-lam * T) := by
        field_simp [hq.ne']
      have hqinv : 0 ≤ 1 / q := div_nonneg zero_le_one hq.le
      nlinarith
    let a : ℝ := max 0 t₀
    have ha0 : 0 ≤ a := le_max_left 0 t₀
    have hat₀ : t₀ ≤ a := le_max_right 0 t₀
    have haT : a ≤ T := max_le hT ht₀_le
    have haI : a ∈ uIcc 0 T := mem_uIcc_of_le ha0 haT
    have hpart1 : ∫ t in (0 : ℝ)..a, h t * r t ≤ 0 := by
      by_cases ht0p : 0 ≤ t₀
      · have haeq : a = t₀ := max_eq_right ht0p
        rw [haeq]
        calc ∫ t in (0 : ℝ)..t₀, h t * r t
            ≤ ∫ _t in (0 : ℝ)..t₀, (0 : ℝ) := by
              refine intervalIntegral.integral_mono_on ht0p
                (hhr_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (haeq ▸ haI)))
                intervalIntegrable_const ?_
              intro t ht
              exact mul_nonpos_of_nonpos_of_nonneg (hh_neg t ht.2)
                (hr_nn t ⟨ht.1, le_trans ht.2 ht₀_le⟩)
          _ = 0 := intervalIntegral.integral_zero
      · have haeq : a = 0 := max_eq_left (le_of_not_ge ht0p)
        rw [haeq, intervalIntegral.integral_same]
    have hpart2 : ∫ t in a..T, h t * r t ≤ ∫ t in a..T, h t := by
      refine intervalIntegral.integral_mono_on haT
        (hhr_int.mono_set (uIcc_subset_uIcc haI right_mem_uIcc))
        (hcont.intervalIntegrable a T) ?_
      intro t ht
      have hht : 0 ≤ h t := hh_pos t (le_trans hat₀ ht.1)
      calc h t * r t ≤ h t * 1 := mul_le_mul_of_nonneg_left (hr_le t ⟨le_trans ha0 ht.1, ht.2⟩) hht
        _ = h t := mul_one _
    have hpart3 : 0 ≤ ∫ t in t₀..a, h t := by
      calc (0 : ℝ) = ∫ _t in t₀..a, (0 : ℝ) := intervalIntegral.integral_zero.symm
        _ ≤ ∫ t in t₀..a, h t :=
          intervalIntegral.integral_mono_on hat₀ intervalIntegrable_const
            (hcont.intervalIntegrable t₀ a) (fun t ht => hh_pos t ht.1)
    have hftc : ∫ t in t₀..T, h t =
        Real.exp (-lam * T) * ((mu * Real.log (mu * q) - mu + 1 / q) / lam) := by
      let F : ℝ → ℝ := fun x =>
        mu * Real.exp (-lam * T) * x + (1 / (q * lam)) * Real.exp (-lam * x)
      have hderiv : ∀ x ∈ uIcc t₀ T, HasDerivAt F (h x) x := by
        intro x _
        have hF1 : HasDerivAt (fun z => mu * Real.exp (-lam * T) * z)
            (mu * Real.exp (-lam * T)) x :=
          ((hasDerivAt_id x).const_mul (mu * Real.exp (-lam * T))).congr_deriv (by ring)
        have hF2 : HasDerivAt (fun z => -lam * z) (-lam) x :=
          ((hasDerivAt_id x).const_mul (-lam)).congr_deriv (by ring)
        have hF3 := (hF2.exp).const_mul (1 / (q * lam))
        exact (hF1.add hF3).congr_deriv (by dsimp [h]; field_simp [hlam.ne', hq.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t₀ T)]
      dsimp [F]
      rw [hexp_t₀, show t₀ = T - Real.log (mu * q) / lam from rfl]
      field_simp [hlam.ne', hq.ne']
      ring
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hhr_int.mono_set (uIcc_subset_uIcc left_mem_uIcc haI))
      (hhr_int.mono_set (uIcc_subset_uIcc haI right_mem_uIcc))
    have hha : IntervalIntegrable h volume t₀ a := hcont.intervalIntegrable t₀ a
    have hhb : IntervalIntegrable h volume a T := hcont.intervalIntegrable a T
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals hha hhb
    linarith

private lemma lb_max_zero_convex4 {a1 a2 a3 a4 x1 x2 x3 x4 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) :
    max 0 (a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4) ≤
      a1 * max 0 x1 + a2 * max 0 x2 + a3 * max 0 x3 + a4 * max 0 x4 := by
  refine max_le ?_ ?_
  · have h1 := mul_nonneg ha1 (le_max_left 0 x1)
    have h2 := mul_nonneg ha2 (le_max_left 0 x2)
    have h3 := mul_nonneg ha3 (le_max_left 0 x3)
    have h4 := mul_nonneg ha4 (le_max_left 0 x4)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 x1) ha1
    have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 x2) ha2
    have h3 := mul_le_mul_of_nonneg_left (le_max_right 0 x3) ha3
    have h4 := mul_le_mul_of_nonneg_left (le_max_right 0 x4) ha4
    linarith

private lemma sum_mooreOffsets (f : Cell → ℝ) :
    ∑ d ∈ mooreOffsets, f d =
      f (-1, -1) + f (-1, 0) + f (-1, 1) + f (0, -1) +
      f (0, 1) + f (1, -1) + f (1, 0) + f (1, 1) := by
  unfold mooreOffsets
  have h1 : ((-1, -1) : Cell) ∉
      ({(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)} : Finset Cell) := by decide
  have h2 : ((-1, 0) : Cell) ∉
      ({(-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)} : Finset Cell) := by decide
  have h3 : ((-1, 1) : Cell) ∉
      ({(0, -1), (0, 1), (1, -1), (1, 0), (1, 1)} : Finset Cell) := by decide
  have h4 : ((0, -1) : Cell) ∉
      ({(0, 1), (1, -1), (1, 0), (1, 1)} : Finset Cell) := by decide
  have h5 : ((0, 1) : Cell) ∉
      ({(1, -1), (1, 0), (1, 1)} : Finset Cell) := by decide
  have h6 : ((1, -1) : Cell) ∉ ({(1, 0), (1, 1)} : Finset Cell) := by decide
  have h7 : ((1, 0) : Cell) ∉ ({(1, 1)} : Finset Cell) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_insert h6,
    Finset.sum_insert h7, Finset.sum_singleton]
  ring

/-- Four-sided exponential denominator for the Laplace–bathtub weight on `squareGrid n`. -/
noncomputable def lbHarmDenom (n : ℕ) (beta' : ℝ) (c : Cell) : ℝ :=
  Real.exp (-beta' * ((c.1 : ℝ) + 1)) + Real.exp (-beta' * ((n : ℝ) - (c.1 : ℝ))) +
  Real.exp (-beta' * ((c.2 : ℝ) + 1)) + Real.exp (-beta' * ((n : ℝ) - (c.2 : ℝ)))

/-- Harmonic inverse four-sided weight `w(c) = (lbHarmDenom n beta' c)⁻¹`. -/
noncomputable def lbHarmWeight (n : ℕ) (beta' : ℝ) (c : Cell) : ℝ :=
  (lbHarmDenom n beta' c)⁻¹

private lemma lbHarmDenom_pos (n : ℕ) (beta' : ℝ) (c : Cell) : 0 < lbHarmDenom n beta' c := by
  unfold lbHarmDenom
  linarith [Real.exp_pos (-beta' * ((c.1 : ℝ) + 1)),
    Real.exp_pos (-beta' * ((n : ℝ) - (c.1 : ℝ))),
    Real.exp_pos (-beta' * ((c.2 : ℝ) + 1)),
    Real.exp_pos (-beta' * ((n : ℝ) - (c.2 : ℝ)))]

private lemma lbHarmWeight_pos (n : ℕ) (beta' : ℝ) (c : Cell) : 0 < lbHarmWeight n beta' c :=
  inv_pos.2 (lbHarmDenom_pos n beta' c)

private lemma lbHarmWeight_le_one_of_not_mem {n : ℕ} {beta' : ℝ} (hβ : 0 < beta')
    {c : Cell} (hc : c ∉ squareGrid n) : lbHarmWeight n beta' c ≤ 1 := by
  rw [squareGrid, mem_rectGrid] at hc
  have hcases : c.1 + 1 ≤ 0 ∨ (n : ℤ) - c.1 ≤ 0 ∨ c.2 + 1 ≤ 0 ∨ (n : ℤ) - c.2 ≤ 0 := by omega
  have hge1 : 1 ≤ lbHarmDenom n beta' c := by
    unfold lbHarmDenom
    have e1 := Real.exp_pos (-beta' * ((c.1 : ℝ) + 1))
    have e2 := Real.exp_pos (-beta' * ((n : ℝ) - (c.1 : ℝ)))
    have e3 := Real.exp_pos (-beta' * ((c.2 : ℝ) + 1))
    have e4 := Real.exp_pos (-beta' * ((n : ℝ) - (c.2 : ℝ)))
    rcases hcases with h | h | h | h
    · have hR : (c.1 : ℝ) + 1 ≤ 0 := by exact_mod_cast h
      have := Real.add_one_le_exp (-beta' * ((c.1 : ℝ) + 1))
      nlinarith
    · have hR : (n : ℝ) - (c.1 : ℝ) ≤ 0 := by exact_mod_cast h
      have := Real.add_one_le_exp (-beta' * ((n : ℝ) - (c.1 : ℝ)))
      nlinarith
    · have hR : (c.2 : ℝ) + 1 ≤ 0 := by exact_mod_cast h
      have := Real.add_one_le_exp (-beta' * ((c.2 : ℝ) + 1))
      nlinarith
    · have hR : (n : ℝ) - (c.2 : ℝ) ≤ 0 := by exact_mod_cast h
      have := Real.add_one_le_exp (-beta' * ((n : ℝ) - (c.2 : ℝ)))
      nlinarith
  unfold lbHarmWeight
  rw [← one_div, div_le_one (lbHarmDenom_pos n beta' c)]
  exact hge1

private lemma lbHarmWeight_center_ge {n : ℕ} {beta' : ℝ} (hβ : 0 < beta') :
    (1 : ℝ) / 4 * Real.exp (beta' * ((n / 2 : ℕ) : ℝ)) ≤
      lbHarmWeight n beta' (((n / 2 : ℕ) : ℤ), ((n / 2 : ℕ) : ℤ)) := by
  let k : ℕ := n / 2
  have h2k : 2 * k ≤ n := by dsimp [k]; omega
  have h2kR : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
  have hd_le : lbHarmDenom n beta' ((k : ℤ), (k : ℤ)) ≤ 4 * Real.exp (-beta' * (k : ℝ)) := by
    unfold lbHarmDenom
    dsimp only
    push_cast
    have t1 : Real.exp (-beta' * ((k : ℝ) + 1)) ≤ Real.exp (-beta' * (k : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have t2 : Real.exp (-beta' * ((n : ℝ) - (k : ℝ))) ≤ Real.exp (-beta' * (k : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hd_pos : 0 < lbHarmDenom n beta' ((k : ℤ), (k : ℤ)) := lbHarmDenom_pos n beta' _
  have hinv_pos : 0 < lbHarmWeight n beta' ((k : ℤ), (k : ℤ)) := lbHarmWeight_pos n beta' _
  have hmul_inv : lbHarmDenom n beta' ((k : ℤ), (k : ℤ)) *
      lbHarmWeight n beta' ((k : ℤ), (k : ℤ)) = 1 :=
    mul_inv_cancel₀ hd_pos.ne'
  have hexp_inv : Real.exp (beta' * (k : ℝ)) * Real.exp (-beta' * (k : ℝ)) = 1 := by
    rw [← Real.exp_add, show beta' * (k : ℝ) + -beta' * (k : ℝ) = 0 by ring, Real.exp_zero]
  have h1 : 1 ≤ 4 * Real.exp (-beta' * (k : ℝ)) * lbHarmWeight n beta' ((k : ℤ), (k : ℤ)) := by
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (beta' * (k : ℝ))).le
  have hr : Real.exp (beta' * (k : ℝ)) *
      (4 * Real.exp (-beta' * (k : ℝ)) * lbHarmWeight n beta' ((k : ℤ), (k : ℤ))) =
      4 * lbHarmWeight n beta' ((k : ℤ), (k : ℤ)) := by
    linear_combination 4 * lbHarmWeight n beta' ((k : ℤ), (k : ℤ)) * hexp_inv
  rw [mul_one, hr] at h2
  linarith

private lemma lb_penalty_sum_le (n : ℕ) {lam beta' : ℝ} (hlam : 0 < lam)
    (hK1 : 1 < Real.exp (lam / 3)) (hKe : Real.exp (lam / 3) ≤ Real.exp 1)
    (hKB : Real.exp (lam / 3) ≤ Real.exp beta') (v : Cell) :
    ∑ u ∈ mooreNeighbors v,
      lbBathtubPenalty lam (Real.exp (lam / 3) / Real.exp beta')
        (lbHarmWeight n beta' v / lbHarmWeight n beta' u) ≤
      3 * ((Real.exp (lam / 3) / Real.exp beta') / lam) *
        (Real.log (Real.exp (lam / 3)) - 1 + 1 / Real.exp (lam / 3)) := by
  set K : ℝ := Real.exp (lam / 3)
  set B : ℝ := Real.exp beta'
  set mu : ℝ := K / B
  have hK_pos : 0 < K := Real.exp_pos _
  have hB_pos : 0 < B := Real.exp_pos _
  have hB_gt1 : 1 < B := by linarith
  have hmu_pos : 0 < mu := div_pos hK_pos hB_pos
  have hmuB : mu * B = K := div_mul_cancel₀ K hB_pos.ne'
  have hmu_le1 : mu ≤ 1 := by nlinarith
  have hBinv_le1 : Real.exp (-beta') ≤ 1 := by
    have : B * Real.exp (-beta') = 1 := by
      show Real.exp beta' * Real.exp (-beta') = 1
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-beta')]
  have hphiK_nn : 0 ≤ Real.log K - 1 + 1 / K := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 hK_pos)
    rw [Real.log_inv] at h
    rw [one_div]
    linarith
  let c : ℝ := (Real.log K - 1 + 1 / K) / (K - 1)
  have hc_nn : 0 ≤ c := div_nonneg hphiK_nn (by linarith)
  let D : ℝ := lbHarmDenom n beta' v
  have hD_pos : 0 < D := lbHarmDenom_pos n beta' v
  let a₁ : ℝ := Real.exp (-beta' * ((v.1 : ℝ) + 1)) / D
  let a₂ : ℝ := Real.exp (-beta' * ((n : ℝ) - (v.1 : ℝ))) / D
  let a₃ : ℝ := Real.exp (-beta' * ((v.2 : ℝ) + 1)) / D
  let a₄ : ℝ := Real.exp (-beta' * ((n : ℝ) - (v.2 : ℝ))) / D
  have ha₁ : 0 ≤ a₁ := div_nonneg (Real.exp_pos _).le hD_pos.le
  have ha₂ : 0 ≤ a₂ := div_nonneg (Real.exp_pos _).le hD_pos.le
  have ha₃ : 0 ≤ a₃ := div_nonneg (Real.exp_pos _).le hD_pos.le
  have ha₄ : 0 ≤ a₄ := div_nonneg (Real.exp_pos _).le hD_pos.le
  have hsum_a : a₁ + a₂ + a₃ + a₄ = 1 := by
    have h : a₁ + a₂ + a₃ + a₄ = D / D := by
      dsimp [a₁, a₂, a₃, a₄, D, lbHarmDenom]; ring
    rw [h, div_self hD_pos.ne']
  have hratio : ∀ d : Cell,
      lbHarmWeight n beta' v / lbHarmWeight n beta' (v.1 + d.1, v.2 + d.2) =
        a₁ * Real.exp (-beta' * (d.1 : ℝ)) + a₂ * Real.exp (beta' * (d.1 : ℝ)) +
        a₃ * Real.exp (-beta' * (d.2 : ℝ)) + a₄ * Real.exp (beta' * (d.2 : ℝ)) := by
    intro d
    have hdu : 0 < lbHarmDenom n beta' (v.1 + d.1, v.2 + d.2) := lbHarmDenom_pos n beta' _
    have hinv : lbHarmWeight n beta' v / lbHarmWeight n beta' (v.1 + d.1, v.2 + d.2) =
        lbHarmDenom n beta' (v.1 + d.1, v.2 + d.2) / D := by
      unfold lbHarmWeight
      dsimp [D]
      field_simp [hD_pos.ne', hdu.ne']
    rw [hinv]
    unfold lbHarmDenom
    dsimp only [a₁, a₂, a₃, a₄]
    push_cast
    have e1 : Real.exp (-beta' * ((v.1 : ℝ) + (d.1 : ℝ) + 1)) =
        Real.exp (-beta' * ((v.1 : ℝ) + 1)) * Real.exp (-beta' * (d.1 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-beta' * ((n : ℝ) - ((v.1 : ℝ) + (d.1 : ℝ)))) =
        Real.exp (-beta' * ((n : ℝ) - (v.1 : ℝ))) * Real.exp (beta' * (d.1 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-beta' * ((v.2 : ℝ) + (d.2 : ℝ) + 1)) =
        Real.exp (-beta' * ((v.2 : ℝ) + 1)) * Real.exp (-beta' * (d.2 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-beta' * ((n : ℝ) - ((v.2 : ℝ) + (d.2 : ℝ)))) =
        Real.exp (-beta' * ((n : ℝ) - (v.2 : ℝ))) * Real.exp (beta' * (d.2 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2, e3, e4]
    ring
  have hterm : ∀ d ∈ mooreOffsets,
      lbPhi (mu * (lbHarmWeight n beta' v / lbHarmWeight n beta' (v.1 + d.1, v.2 + d.2))) ≤
        c * (a₁ * max 0 (mu * Real.exp (-beta' * (d.1 : ℝ)) - 1) +
             a₂ * max 0 (mu * Real.exp (beta' * (d.1 : ℝ)) - 1) +
             a₃ * max 0 (mu * Real.exp (-beta' * (d.2 : ℝ)) - 1) +
             a₄ * max 0 (mu * Real.exp (beta' * (d.2 : ℝ)) - 1)) := by
    intro d hd
    have hbd : ∀ z : ℤ, z = -1 ∨ z = 0 ∨ z = 1 →
        Real.exp (-beta' * (z : ℝ)) ≤ B ∧ Real.exp (beta' * (z : ℝ)) ≤ B := by
      rintro z (rfl | rfl | rfl)
      · push_cast; rw [show -beta' * (-1) = beta' by ring, show beta' * (-1) = -beta' by ring]
        exact ⟨le_rfl, le_trans hBinv_le1 hB_gt1.le⟩
      · push_cast; rw [mul_zero, mul_zero, Real.exp_zero]; exact ⟨hB_gt1.le, hB_gt1.le⟩
      · push_cast
        have hleft : Real.exp (-beta' * (1 : ℝ)) ≤ 1 := by
          rw [show -beta' * (1 : ℝ) = -beta' by ring]
          exact hBinv_le1
        have hright : Real.exp (beta' * (1 : ℝ)) ≤ B := by
          rw [show beta' * (1 : ℝ) = beta' by ring]
        exact ⟨le_trans hleft hB_gt1.le, hright⟩
    have hd1 : d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1 := by
      simp only [mooreOffsets, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hd2 : d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by
      simp only [mooreOffsets, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨h1m, h1p⟩ := hbd d.1 hd1
    obtain ⟨h2m, h2p⟩ := hbd d.2 hd2
    have hq_le : lbHarmWeight n beta' v / lbHarmWeight n beta' (v.1 + d.1, v.2 + d.2) ≤ B := by
      rw [hratio d]
      nlinarith
    have hmq_le : mu * (lbHarmWeight n beta' v / lbHarmWeight n beta' (v.1 + d.1, v.2 + d.2)) ≤ K := by
      nlinarith
    have hsec := lb_phi_secant hK1 hKe hmq_le
    refine le_trans hsec (mul_le_mul_of_nonneg_left ?_ hc_nn)
    have hlin :
        mu * (lbHarmWeight n beta' v / lbHarmWeight n beta' (v.1 + d.1, v.2 + d.2)) - 1 =
          a₁ * (mu * Real.exp (-beta' * (d.1 : ℝ)) - 1) +
          a₂ * (mu * Real.exp (beta' * (d.1 : ℝ)) - 1) +
          a₃ * (mu * Real.exp (-beta' * (d.2 : ℝ)) - 1) +
          a₄ * (mu * Real.exp (beta' * (d.2 : ℝ)) - 1) := by
      rw [hratio d]
      linear_combination hsum_a
    rw [hlin]
    exact lb_max_zero_convex4 ha₁ ha₂ ha₃ ha₄
  have hm_pos : max 0 (mu * Real.exp beta' - 1) = K - 1 := by
    rw [show mu * Real.exp beta' = K from hmuB, max_eq_right (by linarith)]
  have hm_zero : max 0 (mu * Real.exp 0 - 1) = 0 := by
    rw [Real.exp_zero, mul_one, max_eq_left (by linarith)]
  have hm_neg : max 0 (mu * Real.exp (-beta') - 1) = 0 := by
    rw [max_eq_left (by nlinarith)]
  have hsum_nb : ∑ u ∈ mooreNeighbors v,
      lbBathtubPenalty lam mu (lbHarmWeight n beta' v / lbHarmWeight n beta' u) =
      (mu / lam) * ∑ d ∈ mooreOffsets,
        lbPhi (mu * (lbHarmWeight n beta' v / lbHarmWeight n beta' (v.1 + d.1, v.2 + d.2))) := by
    unfold mooreNeighbors
    rw [Finset.sum_image (fun x _ y _ h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ =>
      lbBathtubPenalty_eq_phi hlam hmu_pos
        (div_pos (lbHarmWeight_pos n beta' v) (lbHarmWeight_pos n beta' _)))
  rw [hsum_nb]
  have hphi_sum : ∑ d ∈ mooreOffsets,
      lbPhi (mu * (lbHarmWeight n beta' v / lbHarmWeight n beta' (v.1 + d.1, v.2 + d.2))) ≤
      3 * (Real.log K - 1 + 1 / K) := by
    calc ∑ d ∈ mooreOffsets,
          lbPhi (mu * (lbHarmWeight n beta' v / lbHarmWeight n beta' (v.1 + d.1, v.2 + d.2)))
        ≤ ∑ d ∈ mooreOffsets,
            c * (a₁ * max 0 (mu * Real.exp (-beta' * (d.1 : ℝ)) - 1) +
                 a₂ * max 0 (mu * Real.exp (beta' * (d.1 : ℝ)) - 1) +
                 a₃ * max 0 (mu * Real.exp (-beta' * (d.2 : ℝ)) - 1) +
                 a₄ * max 0 (mu * Real.exp (beta' * (d.2 : ℝ)) - 1)) :=
          Finset.sum_le_sum hterm
      _ = c * (a₁ * (∑ d ∈ mooreOffsets, max 0 (mu * Real.exp (-beta' * (d.1 : ℝ)) - 1)) +
               a₂ * (∑ d ∈ mooreOffsets, max 0 (mu * Real.exp (beta' * (d.1 : ℝ)) - 1)) +
               a₃ * (∑ d ∈ mooreOffsets, max 0 (mu * Real.exp (-beta' * (d.2 : ℝ)) - 1)) +
               a₄ * (∑ d ∈ mooreOffsets, max 0 (mu * Real.exp (beta' * (d.2 : ℝ)) - 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = c * (3 * (K - 1)) := by
          have s1 : ∑ d ∈ mooreOffsets, max 0 (mu * Real.exp (-beta' * (d.1 : ℝ)) - 1) =
              3 * (K - 1) := by
            rw [sum_mooreOffsets]
            dsimp only
            simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero,
              neg_neg, hm_pos, hm_zero, hm_neg]
            ring
          have s2 : ∑ d ∈ mooreOffsets, max 0 (mu * Real.exp (beta' * (d.1 : ℝ)) - 1) =
              3 * (K - 1) := by
            rw [sum_mooreOffsets]
            dsimp only
            simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero,
              hm_pos, hm_zero, hm_neg]
            ring
          have s3 : ∑ d ∈ mooreOffsets, max 0 (mu * Real.exp (-beta' * (d.2 : ℝ)) - 1) =
              3 * (K - 1) := by
            rw [sum_mooreOffsets]
            dsimp only
            simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero,
              neg_neg, hm_pos, hm_zero, hm_neg]
            ring
          have s4 : ∑ d ∈ mooreOffsets, max 0 (mu * Real.exp (beta' * (d.2 : ℝ)) - 1) =
              3 * (K - 1) := by
            rw [sum_mooreOffsets]
            dsimp only
            simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero,
              hm_pos, hm_zero, hm_neg]
            ring
          rw [s1, s2, s3, s4]
          have hfac : c * (a₁ * (3 * (K - 1)) + a₂ * (3 * (K - 1)) +
              a₃ * (3 * (K - 1)) + a₄ * (3 * (K - 1))) =
              c * ((a₁ + a₂ + a₃ + a₄) * (3 * (K - 1))) := by ring
          rw [hfac, hsum_a, one_mul]
      _ = 3 * (Real.log K - 1 + 1 / K) := by
          dsimp [c]; field_simp [(sub_pos.2 hK1).ne']
  have hml : 0 ≤ mu / lam := div_nonneg hmu_pos.le hlam.le
  nlinarith

private lemma lb_laplace_weighted_sum (n : ℕ) (sched : ValidSchedule (squareGrid n))
    {lam beta' : ℝ} (hlam : 0 < lam) (hβ : 0 < beta')
    (hK1 : 1 < Real.exp (lam / 3)) (hKe : Real.exp (lam / 3) ≤ Real.exp 1)
    (hKB : Real.exp (lam / 3) ≤ Real.exp beta') :
    (3 * (Real.exp (lam / 3) - 1) / Real.exp beta' - 1) *
        ∑ v ∈ squareGrid n, lbHarmWeight n beta' v * Real.exp (-lam * sched.deathTime v) ≤
      8 * (n : ℝ) ^ 2 := by
  let S : Finset Cell := squareGrid n
  set U : Finset Cell := exteriorBoundary S ∪ S
  set w : Cell → ℝ := lbHarmWeight n beta'
  set K : ℝ := Real.exp (lam / 3)
  set B : ℝ := Real.exp beta'
  set mu : ℝ := K / B
  set F : ℝ := 3 * (K - 1) / B
  set M : ℝ := makespan sched
  have hK_pos : 0 < K := Real.exp_pos _
  have hB_pos : 0 < B := Real.exp_pos _
  have hmu_pos : 0 < mu := div_pos hK_pos hB_pos
  have hM_nn : 0 ≤ M := makespan_nonneg sched
  have hrate_int_M : ∀ u v, v ∈ S → IntervalIntegrable (sched.rate u v) volume 0 M := by
    intro u v hv
    have htvM : sched.deathTime v ≤ M := deathTime_le_makespan sched hv
    have htail : IntervalIntegrable (sched.rate u v) volume (sched.deathTime v) M :=
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (sched.deathTime v) M).congr_uIoo
        (fun t ht => by
          rw [Set.uIoo_of_le htvM] at ht
          exact (sched.rate_after_death u v t ht.1).symm)
    exact (sched.rate_integrable u v).trans htail
  have hint_ext_right : ∀ u v, v ∈ S →
      ∫ t in (0 : ℝ)..(sched.deathTime v), Real.exp (-lam * t) * sched.rate u v t =
        ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t := by
    intro u v hv
    have htvM : sched.deathTime v ≤ M := deathTime_le_makespan sched hv
    have htot : IntervalIntegrable (fun t => Real.exp (-lam * t) * sched.rate u v t) volume 0 M :=
      IntervalIntegrable.continuousOn_mul (hrate_int_M u v hv) (by fun_prop)
    have htvI : sched.deathTime v ∈ uIcc 0 M := mem_uIcc_of_le (sched.deathTime_nonneg v) htvM
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (htot.mono_set (uIcc_subset_uIcc left_mem_uIcc htvI))
      (htot.mono_set (uIcc_subset_uIcc htvI right_mem_uIcc))
    have hz : ∫ t in (sched.deathTime v)..M, Real.exp (-lam * t) * sched.rate u v t = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le htvM (g := fun _ => (0 : ℝ))
        (fun t ht => by rw [sched.rate_after_death u v t ht.1, mul_zero]),
        intervalIntegral.integral_zero]
    linarith
  have htree : ∀ v ∈ S,
      (F / lam) * (w v * Real.exp (-lam * sched.deathTime v)) ≤
        ∑ u ∈ mooreNeighbors v,
          w u * ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t := by
    intro v hv
    have hwv : 0 < w v := lbHarmWeight_pos n beta' v
    have hper : ∀ u ∈ mooreNeighbors v,
        mu * Real.exp (-lam * sched.deathTime v) *
            (∫ t in (0 : ℝ)..(sched.deathTime v), sched.rate u v t) -
          Real.exp (-lam * sched.deathTime v) * lbBathtubPenalty lam mu (w v / w u) ≤
        (w u / w v) *
          ∫ t in (0 : ℝ)..(sched.deathTime v), Real.exp (-lam * t) * sched.rate u v t := by
      intro u hu
      have hwu : 0 < w u := lbHarmWeight_pos n beta' u
      have hb := lb_single_bathtub_fwd hlam hmu_pos (div_pos hwv hwu)
        (sched.deathTime_nonneg v) (sched.rate_integrable u v)
        (fun t _ => sched.rate_nonneg u v t)
        (fun t _ => rate_le_one_of_mem_mooreNeighbors sched t hu)
      rwa [show 1 / (w v / w u) = w u / w v by field_simp [hwv.ne', hwu.ne']] at hb
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hwork : ∑ u ∈ mooreNeighbors v,
        ∫ t in (0 : ℝ)..(sched.deathTime v), sched.rate u v t = 1 := by
      rw [← intervalIntegral.integral_finsetSum (fun u _ => sched.rate_integrable u v)]
      exact sched.tree_completed v hv
    rw [hwork, mul_one] at hsum
    have hpen : ∑ u ∈ mooreNeighbors v, lbBathtubPenalty lam mu (w v / w u) ≤
        3 * (mu / lam) * (Real.log K - 1 + 1 / K) :=
      lb_penalty_sum_le n hlam hK1 hKe hKB v
    have hcoef : F / lam = mu - 3 * (mu / lam) * (Real.log K - 1 + 1 / K) := by
      have hlogK : Real.log K = lam / 3 := Real.log_exp (lam / 3)
      rw [hlogK]
      dsimp [F, mu]
      field_simp [hlam.ne', hK_pos.ne', hB_pos.ne']
      ring
    have hdiv : (F / lam) * Real.exp (-lam * sched.deathTime v) ≤
        ∑ u ∈ mooreNeighbors v,
          (w u / w v) * ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t := by
      have hrew : ∑ u ∈ mooreNeighbors v,
            (w u / w v) *
              ∫ t in (0 : ℝ)..(sched.deathTime v), Real.exp (-lam * t) * sched.rate u v t =
          ∑ u ∈ mooreNeighbors v,
            (w u / w v) * ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t :=
        Finset.sum_congr rfl (fun u _ => by rw [hint_ext_right u v hv])
      rw [← hrew, hcoef]
      nlinarith [Real.exp_pos (-lam * sched.deathTime v)]
    have hmul := mul_le_mul_of_nonneg_left hdiv hwv.le
    rw [Finset.mul_sum] at hmul
    have hrhs : ∑ u ∈ mooreNeighbors v,
        w v * ((w u / w v) * ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t) =
        ∑ u ∈ mooreNeighbors v,
          w u * ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      field_simp [hwv.ne']
    rw [hrhs] at hmul
    linarith
  have hU_closed : ∀ v ∈ S, ∀ u ∈ mooreNeighbors v, u ∈ U := by
    intro v hv u hu
    by_cases huS : u ∈ S
    · exact Finset.mem_union_right _ huS
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨?_, huS⟩)
      exact Finset.mem_biUnion.2 ⟨v, hv, hu⟩
  have hswap :
      ∑ v ∈ S, ∑ u ∈ mooreNeighbors v,
        w u * ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t =
      ∑ u ∈ U, w u * ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S),
        ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t := by
    calc ∑ v ∈ S, ∑ u ∈ mooreNeighbors v,
            w u * ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t
        = ∑ v ∈ S, ∑ u ∈ U,
            if u ∈ mooreNeighbors v then
              w u * ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t
            else 0 := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u
          simp only [Finset.mem_filter]
          exact ⟨fun hu => ⟨hU_closed v hv u hu, hu⟩, fun hu => hu.2⟩
      _ = ∑ u ∈ U, ∑ v ∈ S,
            if u ∈ mooreNeighbors v then
              w u * ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t
            else 0 := Finset.sum_comm
      _ = ∑ u ∈ U, w u * ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S),
            ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext v
          simp only [Finset.mem_filter, mem_mooreNeighbors_iff]
          exact ⟨fun ⟨hv, h⟩ => ⟨mooreAdj_symm h, hv⟩, fun ⟨h, hv⟩ => ⟨hv, mooreAdj_symm h⟩⟩
  have hworker : ∀ u ∈ U,
      w u * ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S),
          ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t ≤
        w u * (Real.exp (-lam * sched.deathTime u) / lam) := by
    intro u _
    refine mul_le_mul_of_nonneg_left ?_ (lbHarmWeight_pos n beta' u).le
    have htuM : sched.deathTime u ≤ M := by
      by_cases huS : u ∈ S
      · exact deathTime_le_makespan sched huS
      · rw [sched.deathTime_ext u huS]; exact hM_nn
    have htuI : sched.deathTime u ∈ uIcc 0 M := mem_uIcc_of_le (sched.deathTime_nonneg u) htuM
    have htrim : ∀ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S),
        ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t =
          ∫ t in (sched.deathTime u)..M, Real.exp (-lam * t) * sched.rate u v t := by
      intro v hv
      have htot : IntervalIntegrable
          (fun t => Real.exp (-lam * t) * sched.rate u v t) volume 0 M :=
        IntervalIntegrable.continuousOn_mul (hrate_int_M u v (Finset.mem_filter.1 hv).2) (by fun_prop)
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (htot.mono_set (uIcc_subset_uIcc left_mem_uIcc htuI))
        (htot.mono_set (uIcc_subset_uIcc htuI right_mem_uIcc))
      have hz : ∫ t in (0 : ℝ)..(sched.deathTime u),
          Real.exp (-lam * t) * sched.rate u v t = 0 := by
        rw [intervalIntegral.integral_congr_Ioo_of_le (sched.deathTime_nonneg u)
          (g := fun _ => (0 : ℝ))
          (fun t ht => by rw [sched.rate_before_empty u v t ht.2, mul_zero]),
          intervalIntegral.integral_zero]
      linarith
    rw [Finset.sum_congr rfl htrim]
    rw [← intervalIntegral.integral_finsetSum (fun v hv =>
      (IntervalIntegrable.continuousOn_mul
        (hrate_int_M u v (Finset.mem_filter.1 hv).2) (by fun_prop)).mono_set
        (uIcc_subset_uIcc htuI right_mem_uIcc))]
    have hpull : (fun t => ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S),
          Real.exp (-lam * t) * sched.rate u v t) =
        (fun t => Real.exp (-lam * t) *
          ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S), sched.rate u v t) := by
      funext t; rw [← Finset.mul_sum]
    rw [hpull]
    have hru_int : IntervalIntegrable
        (fun t => ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S), sched.rate u v t)
        volume (sched.deathTime u) M := by
      have hfn : (fun t => ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S), sched.rate u v t) =
          ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S), sched.rate u v := by
        funext t; rw [Finset.sum_apply]
      rw [hfn]
      exact IntervalIntegrable.sum _ (fun v hv =>
        (hrate_int_M u v (Finset.mem_filter.1 hv).2).mono_set
          (uIcc_subset_uIcc htuI right_mem_uIcc))
    refine laplace_worker_output_le hlam (sched.deathTime_nonneg u) htuM hru_int (fun t _ => ?_)
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.1 hx).1)
        (fun x _ _ => sched.rate_nonneg u x t))
      (sched.worker_capacity u t)
  have hall : (F / lam) * ∑ v ∈ S, w v * Real.exp (-lam * sched.deathTime v) ≤
      (1 / lam) * ∑ u ∈ U, w u * Real.exp (-lam * sched.deathTime u) := by
    calc (F / lam) * ∑ v ∈ S, w v * Real.exp (-lam * sched.deathTime v)
        = ∑ v ∈ S, (F / lam) * (w v * Real.exp (-lam * sched.deathTime v)) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ S, ∑ u ∈ mooreNeighbors v,
            w u * ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t :=
          Finset.sum_le_sum htree
      _ = ∑ u ∈ U, w u * ∑ v ∈ (mooreNeighbors u).filter (fun x => x ∈ S),
            ∫ t in (0 : ℝ)..M, Real.exp (-lam * t) * sched.rate u v t := hswap
      _ ≤ ∑ u ∈ U, w u * (Real.exp (-lam * sched.deathTime u) / lam) :=
          Finset.sum_le_sum hworker
      _ = (1 / lam) * ∑ u ∈ U, w u * Real.exp (-lam * sched.deathTime u) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => by ring)
  have hsplitU : ∑ u ∈ U, w u * Real.exp (-lam * sched.deathTime u) =
      (∑ u ∈ exteriorBoundary S, w u * Real.exp (-lam * sched.deathTime u)) +
        ∑ v ∈ S, w v * Real.exp (-lam * sched.deathTime v) :=
    Finset.sum_union Finset.sdiff_disjoint
  have hext_card : (exteriorBoundary S).card ≤ 8 * (n * n) := by
    calc (exteriorBoundary S).card
        ≤ (S.biUnion mooreNeighbors).card :=
          Finset.card_le_card (fun x hx => (Finset.mem_sdiff.1 hx).1)
      _ ≤ ∑ v ∈ S, (mooreNeighbors v).card := Finset.card_biUnion_le
      _ = ∑ _v ∈ S, 8 := Finset.sum_congr rfl (fun v _ => card_mooreNeighbors v)
      _ = S.card * 8 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 8 * (n * n) := by rw [card_squareGrid]; ring
  have hext_sum : ∑ u ∈ exteriorBoundary S, w u * Real.exp (-lam * sched.deathTime u) ≤
      8 * (n : ℝ) ^ 2 := by
    calc ∑ u ∈ exteriorBoundary S, w u * Real.exp (-lam * sched.deathTime u)
        ≤ ∑ _u ∈ exteriorBoundary S, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have huS : u ∉ S := (Finset.mem_sdiff.1 hu).2
          rw [sched.deathTime_ext u huS, mul_zero, Real.exp_zero, mul_one]
          exact lbHarmWeight_le_one_of_not_mem hβ huS
      _ = ((exteriorBoundary S).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 8 * (n : ℝ) ^ 2 := by
          have hR : ((exteriorBoundary S).card : ℝ) ≤ ((8 * (n * n) : ℕ) : ℝ) := by
            exact_mod_cast hext_card
          push_cast at hR
          linarith [show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
  have hmul_lam := mul_le_mul_of_nonneg_left hall hlam.le
  have eL : lam * ((F / lam) * ∑ v ∈ S, w v * Real.exp (-lam * sched.deathTime v)) =
      F * ∑ v ∈ S, w v * Real.exp (-lam * sched.deathTime v) := by field_simp [hlam.ne']
  have eR : lam * ((1 / lam) * ∑ u ∈ U, w u * Real.exp (-lam * sched.deathTime u)) =
      ∑ u ∈ U, w u * Real.exp (-lam * sched.deathTime u) := by field_simp [hlam.ne']
  rw [eL, eR, hsplitU] at hmul_lam
  change (F - 1) * (∑ v ∈ squareGrid n,
      w v * Real.exp (-lam * sched.deathTime v)) ≤ 8 * (n : ℝ) ^ 2
  have hmul_explicit :
      F * (∑ v ∈ squareGrid n, lbHarmWeight n beta' v * Real.exp (-lam * sched.deathTime v)) ≤
        (∑ u ∈ exteriorBoundary (squareGrid n),
          lbHarmWeight n beta' u * Real.exp (-lam * sched.deathTime u)) +
        ∑ v ∈ squareGrid n, lbHarmWeight n beta' v * Real.exp (-lam * sched.deathTime v) := by
    simpa [S, w] using hmul_lam
  have hsub :
      (F - 1) * (∑ v ∈ squareGrid n, lbHarmWeight n beta' v * Real.exp (-lam * sched.deathTime v)) ≤
        ∑ u ∈ exteriorBoundary (squareGrid n),
          lbHarmWeight n beta' u * Real.exp (-lam * sched.deathTime u) := by
    rw [sub_mul, one_mul]
    linarith [hmul_explicit]
  have hext_explicit :
      (∑ u ∈ exteriorBoundary (squareGrid n),
        lbHarmWeight n beta' u * Real.exp (-lam * sched.deathTime u)) ≤ 8 * (n : ℝ) ^ 2 := by
    simpa [S, w] using hext_sum
  exact le_trans hsub hext_explicit

private lemma lb_core_liminf {x : ℝ} (hx : 0 < x)
    (hK_gt : 3 / 2 < Real.exp x) (hx1 : x ≤ 1) :
    Real.log (3 * (Real.exp x - 1)) / (6 * x) ≤
      Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop := by
  set lam : ℝ := 3 * x
  have hlam : 0 < lam := by linarith
  have hlam3 : lam / 3 = x := by dsimp [lam]; ring
  set K : ℝ := Real.exp x
  have hK1 : 1 < K := by linarith
  have hKe : K ≤ Real.exp 1 := Real.exp_le_exp.2 hx1
  set beta : ℝ := Real.log (3 * (K - 1))
  have h3K : K < 3 * (K - 1) := by linarith
  have hlogK_lt : Real.log K < beta :=
    Real.log_lt_log (Real.exp_pos x) h3K
  have hbeta'_le : ∀ beta' : ℝ, Real.log K < beta' → beta' < beta →
      beta' / (2 * lam) ≤ Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop := by
    intro beta' hlo hhi
    have hβ : 0 < beta' := lt_trans (Real.log_pos hK1) hlo
    set B : ℝ := Real.exp beta'
    have hKB : K ≤ B := by
      have h := Real.exp_le_exp.2 hlo.le
      rwa [Real.exp_log (Real.exp_pos x)] at h
    have hB_lt : B < 3 * (K - 1) := by
      have h := Real.exp_lt_exp.2 hhi
      rwa [Real.exp_log (by linarith : 0 < 3 * (K - 1))] at h
    set F : ℝ := 3 * (K - 1) / B
    have hF1 : 0 < F - 1 := by
      have hB_pos : 0 < B := Real.exp_pos beta'
      have e : F * B = 3 * (K - 1) := div_mul_cancel₀ _ hB_pos.ne'
      nlinarith
    have hstep_n : ∀ n : ℕ, 1 ≤ n →
        beta' * ((n : ℝ) - 1) / 2 - Real.log (32 / (F - 1)) - 2 * Real.log (n : ℝ) ≤
          lam * T_square n := by
      intro n hn
      obtain ⟨s0, _⟩ := exists_row_schedule_squareGrid n
      have hT : (beta' * ((n : ℝ) - 1) / 2 - Real.log (32 / (F - 1)) - 2 * Real.log (n : ℝ)) / lam ≤
          T_square n := by
        refine le_optTime_of_forall ⟨s0⟩ (fun sched => ?_)
        have hws : (F - 1) * ∑ v ∈ squareGrid n,
            lbHarmWeight n beta' v * Real.exp (-lam * sched.deathTime v) ≤ 8 * (n : ℝ) ^ 2 := by
          have h := lb_laplace_weighted_sum n sched hlam hβ
            (by rw [hlam3]; exact hK1) (by rw [hlam3]; exact hKe) (by rw [hlam3]; exact hKB)
          rw [hlam3] at h
          exact h
        let c : Cell := (((n / 2 : ℕ) : ℤ), ((n / 2 : ℕ) : ℤ))
        have hc : c ∈ squareGrid n := by rw [squareGrid, mem_rectGrid]; dsimp [c]; omega
        have hsingle : lbHarmWeight n beta' c * Real.exp (-lam * makespan sched) ≤
            ∑ v ∈ squareGrid n,
              lbHarmWeight n beta' v * Real.exp (-lam * sched.deathTime v) := by
          have hex : Real.exp (-lam * makespan sched) ≤ Real.exp (-lam * sched.deathTime c) :=
            Real.exp_le_exp.2 (by nlinarith [deathTime_le_makespan sched hc])
          exact le_trans
            (mul_le_mul_of_nonneg_left hex (lbHarmWeight_pos n beta' c).le)
            (Finset.single_le_sum
              (fun v _ => mul_nonneg (lbHarmWeight_pos n beta' v).le
                (Real.exp_pos (-lam * sched.deathTime v)).le) hc)
        have hwc : (1 / 4) * Real.exp (beta' * ((n / 2 : ℕ) : ℝ)) ≤ lbHarmWeight n beta' c :=
          lbHarmWeight_center_ge hβ
        have hprod1 : (F - 1) * ((1 / 4) * Real.exp (beta' * ((n / 2 : ℕ) : ℝ)) *
            Real.exp (-lam * makespan sched)) ≤ 8 * (n : ℝ) ^ 2 := by
          have h1 : (1 / 4) * Real.exp (beta' * ((n / 2 : ℕ) : ℝ)) *
              Real.exp (-lam * makespan sched) ≤
              lbHarmWeight n beta' c * Real.exp (-lam * makespan sched) :=
            mul_le_mul_of_nonneg_right hwc (Real.exp_pos _).le
          exact le_trans (mul_le_mul_of_nonneg_left (le_trans h1 hsingle) hF1.le) hws
        have hprod2 : Real.exp (beta' * ((n / 2 : ℕ) : ℝ)) ≤
            (32 / (F - 1)) * (n : ℝ) ^ 2 * Real.exp (lam * makespan sched) := by
          have hm := mul_le_mul_of_nonneg_right hprod1 (Real.exp_pos (lam * makespan sched)).le
          have hcan : Real.exp (-lam * makespan sched) * Real.exp (lam * makespan sched) = 1 := by
            rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
          have hlhs : (F - 1) * ((1 / 4) * Real.exp (beta' * ((n / 2 : ℕ) : ℝ)) *
              Real.exp (-lam * makespan sched)) * Real.exp (lam * makespan sched) =
              ((F - 1) / 4) * Real.exp (beta' * ((n / 2 : ℕ) : ℝ)) := by
            linear_combination ((F - 1) / 4) * Real.exp (beta' * ((n / 2 : ℕ) : ℝ)) * hcan
          rw [hlhs] at hm
          have hdiv := mul_le_mul_of_nonneg_left hm (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hF1.le)
          have e1 : (4 / (F - 1)) * (((F - 1) / 4) * Real.exp (beta' * ((n / 2 : ℕ) : ℝ))) =
              Real.exp (beta' * ((n / 2 : ℕ) : ℝ)) := by field_simp [hF1.ne']
          have e2 : (4 / (F - 1)) * (8 * (n : ℝ) ^ 2 * Real.exp (lam * makespan sched)) =
              (32 / (F - 1)) * (n : ℝ) ^ 2 * Real.exp (lam * makespan sched) := by
            field_simp [hF1.ne']; ring
          rwa [e1, e2] at hdiv
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h32_pos : 0 < 32 / (F - 1) := div_pos (by norm_num) hF1
        have hrhs_pos : 0 < (32 / (F - 1)) * (n : ℝ) ^ 2 * Real.exp (lam * makespan sched) := by
          positivity
        have hlog := (Real.log_le_log_iff (Real.exp_pos _) hrhs_pos).2 hprod2
        rw [Real.log_exp,
          Real.log_mul (mul_pos h32_pos (sq_pos_of_pos hn_pos)).ne' (Real.exp_pos _).ne',
          Real.log_mul h32_pos.ne' (sq_pos_of_pos hn_pos).ne',
          Real.log_pow, Real.log_exp] at hlog
        push_cast at hlog
        have hhalf : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
          have hnat : n ≤ 2 * (n / 2) + 1 := by omega
          have hR : (n : ℝ) ≤ ((2 * (n / 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hR
          linarith
        have hdiv : ((beta' * ((n : ℝ) - 1) / 2 - Real.log (32 / (F - 1)) -
            2 * Real.log (n : ℝ)) / lam) * lam =
            beta' * ((n : ℝ) - 1) / 2 - Real.log (32 / (F - 1)) - 2 * Real.log (n : ℝ) :=
          div_mul_cancel₀ _ hlam.ne'
        nlinarith
      have hdiv : lam * ((beta' * ((n : ℝ) - 1) / 2 - Real.log (32 / (F - 1)) -
          2 * Real.log (n : ℝ)) / lam) =
          beta' * ((n : ℝ) - 1) / 2 - Real.log (32 / (F - 1)) - 2 * Real.log (n : ℝ) :=
        mul_div_cancel₀ _ hlam.ne'
      nlinarith
    have heps : ∀ eps : ℝ, 0 < eps →
        beta' / (2 * lam) - eps ≤ Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop := by
      intro eps heps
      let δ : ℝ := lam * eps / 4
      have hδ : 0 < δ := by positivity
      let C : ℝ := beta' / 2 + Real.log (32 / (F - 1)) - 2 * Real.log δ
      obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * C / (lam * eps)))
      refine Filter.le_liminf_of_le
        (Filter.isCoboundedUnder_ge_of_le atTop T_square_div_le_one) ?_
      refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      have hnR_gt : max 1 (2 * C / (lam * eps)) < (n : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast hn)
      have hn_pos_R : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hnR_gt
      have hn1 : 1 ≤ n := by
        by_contra h0
        have : n = 0 := by omega
        subst this
        norm_num at hn_pos_R
      have hlog_n : Real.log (n : ℝ) ≤ δ * (n : ℝ) - Real.log δ := by
        have h1 := Real.log_le_sub_one_of_pos (mul_pos hδ (by linarith : (0 : ℝ) < (n : ℝ)))
        rw [Real.log_mul hδ.ne' (by linarith : (n : ℝ) ≠ 0)] at h1
        linarith
      have hC_le : C ≤ (lam * eps / 2) * (n : ℝ) := by
        have h2 : 2 * C / (lam * eps) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hnR_gt
        have hle_pos : 0 < lam * eps := mul_pos hlam heps
        have e : (2 * C / (lam * eps)) * (lam * eps) = 2 * C := div_mul_cancel₀ _ hle_pos.ne'
        nlinarith
      have hsn := hstep_n n hn1
      have hlin : (beta' / 2 - lam * eps) * (n : ℝ) ≤ lam * T_square n := by
        dsimp [C, δ] at hC_le hlog_n
        have hexp : beta' * ((n : ℝ) - 1) / 2 = (beta' / 2) * (n : ℝ) - beta' / 2 := by ring
        have hfac : (beta' / 2 - lam * eps) * (n : ℝ) =
            (beta' / 2) * (n : ℝ) - (lam * eps) * (n : ℝ) := by ring
        have hq : 2 * ((lam * eps / 4) * (n : ℝ)) + (lam * eps / 2) * (n : ℝ) =
            (lam * eps) * (n : ℝ) := by ring
        linarith
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have eL : (beta' / (2 * lam) - eps) * (lam * (n : ℝ)) =
          (beta' / 2 - lam * eps) * (n : ℝ) := by field_simp [hlam.ne']
      have eR : (T_square n / (n : ℝ)) * (lam * (n : ℝ)) = lam * T_square n := by
        field_simp [hn0]
      nlinarith [mul_pos hlam (by linarith : (0 : ℝ) < (n : ℝ))]
    by_contra hlt
    push_neg at hlt
    set L : ℝ := Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop
    have h := heps ((beta' / (2 * lam) - L) / 2) (by linarith)
    linarith
  have hgoal : beta / (2 * lam) ≤ Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop := by
    by_contra hlt
    push_neg at hlt
    set L : ℝ := Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop
    have h2L : 2 * lam * L < beta := by
      have e : (beta / (2 * lam)) * (2 * lam) = beta := div_mul_cancel₀ _ (by linarith)
      nlinarith
    have hm_lt : max (Real.log K) (2 * lam * L) < beta := max_lt hlogK_lt h2L
    let beta' : ℝ := (max (Real.log K) (2 * lam * L) + beta) / 2
    have hlo : Real.log K < beta' :=
      lt_of_le_of_lt (le_max_left (Real.log K) (2 * lam * L)) (by dsimp [beta']; linarith [hm_lt])
    have hhi : beta' < beta := by dsimp [beta']; linarith
    have hL_lt : 2 * lam * L < beta' :=
      lt_of_le_of_lt (le_max_right (Real.log K) (2 * lam * L)) (by dsimp [beta']; linarith [hm_lt])
    have hb := hbeta'_le beta' hlo hhi
    have e : (beta' / (2 * lam)) * (2 * lam) = beta' := div_mul_cancel₀ _ (by linarith)
    nlinarith
  rwa [show 2 * lam = 6 * x by dsimp [lam]; ring] at hgoal

/--
**Laplace–Bathtub Asymptotic Lower Bound**:
For every `λ > 0` with `3(e^{λ/3} - 1) > 1`:
  `liminf_{n → ∞} T(n × n) / n ≥ log(3 (e^{λ/3} - 1)) / (2 λ)`.
-/
theorem liminf_T_square_div_ge (lam : ℝ) (hlam : 0 < lam)
    (hpos : 1 < 3 * (Real.exp (lam / 3) - 1)) :
    Real.log (3 * (Real.exp (lam / 3) - 1)) / (2 * lam)
      ≤ Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop := by
  set x : ℝ := lam / 3
  have hx : 0 < x := by dsimp [x]; linarith
  have h1_bound : Real.log (3 * (Real.exp 1 - 1)) / 6 ≤
      Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop := by
    have h := lb_core_liminf zero_lt_one (lt_trans (by norm_num) lb_exp_one_bounds.1) le_rfl
    rwa [mul_one] at h
  rw [show 2 * lam = 6 * x by dsimp [x]; ring]
  by_cases hle : Real.exp x ≤ 3 / 2
  · exact le_trans (lb_g_le_g_one_of_exp_le hx hpos hle) h1_bound
  · by_cases hx1 : 1 ≤ x
    · exact le_trans (lb_g_le_g_one_of_one_le hx1) h1_bound
    · exact lb_core_liminf hx (lt_of_not_ge hle) (le_of_not_ge hx1)

/-- The Laplace–bathtub bound function `γ_LB(λ) = log(3(e^{λ/3} - 1)) / (2 λ)`. -/
noncomputable def laplaceLowerBoundFn (lam : ℝ) : ℝ :=
  Real.log (3 * (Real.exp (lam / 3) - 1)) / (2 * lam)

/-- Explicit rational instantiation at `λ = 2.817832` (`γ_LB ≈ 0.273632`). -/
theorem liminf_T_square_div_ge_opt :
    laplaceLowerBoundFn (2817832 / 1000000)
      ≤ Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop := by
  apply liminf_T_square_div_ge
  · norm_num
  · have hexp := Real.add_one_le_exp ((2817832 / 1000000 : ℝ) / 3)
    linarith

end TreeCutting
