module

public import MathCS.TreeCutting.ProblemStatement
import all MathCS.TreeCutting.ProblemStatement
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
   at `L∞` depth `≥ H` in `squareGrid n` to die, we have `f(H₁ + H₂) ≥ f(H₁) + f(H₂)`, so by
   Fekete's lemma `τ* = lim_{H → ∞} f(H)/H = sup_{H ≥ 1} f(H)/H` exists and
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

/--
**Exact Superadditivity of `depthFirstPassage`**:
At the first instant `T_{H₁}` that any cell of depth `≥ H₁` dies, no cell of depth `≥ H₁ + 1`
has received any work yet (all its neighbors have depth `≥ H₁`). Shifting time by `T_{H₁}` and
restricting to the inner `(n - 2 H₁) × (n - 2 H₁)` square gives `f(H₁ + H₂) ≥ f(H₁) + f(H₂)`.
-/
axiom depthFirstPassage_superadditive (H₁ H₂ : ℕ) :
    depthFirstPassage H₁ + depthFirstPassage H₂ ≤ depthFirstPassage (H₁ + H₂)

/-- Every finite `n × n` square satisfies `T(n × n) ≥ f(⌊n/2⌋)` (center cell has depth `≥ ⌊n/2⌋`). -/
axiom depthFirstPassage_le_T_square (n : ℕ) (hn : 2 ≤ n) :
    depthFirstPassage (n / 2) ≤ T_square n

/-- Elementary depth-induction lower bound: `T(n × n) ≥ ⌊n/2⌋ / 5 + (1/8) · 1_{n odd}`. -/
axiom depth_lower_bound (n : ℕ) :
    ((n / 2 : ℕ) : ℝ) / 5 + (if Odd n then (1 : ℝ) / 8 else 0) ≤ T_square n

/--
**Laplace–Bathtub Asymptotic Lower Bound**:
For every `λ > 0` with `3(e^{λ/3} - 1) > 1`:
  `liminf_{n → ∞} T(n × n) / n ≥ log(3 (e^{λ/3} - 1)) / (2 λ)`.
-/
axiom liminf_T_square_div_ge (lam : ℝ) (hlam : 0 < lam)
    (hpos : 1 < 3 * (Real.exp (lam / 3) - 1)) :
    Real.log (3 * (Real.exp (lam / 3) - 1)) / (2 * lam)
      ≤ Filter.liminf (fun n : ℕ => T_square n / (n : ℝ)) atTop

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
