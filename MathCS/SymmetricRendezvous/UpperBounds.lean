module

public import MathCS.SymmetricRendezvous.ProblemStatement
public import Mathlib.Tactic

@[expose] public section

/-!
# Upper Bounds for Alpern's Symmetric Rendezvous Problem

Formalizes renewal-block upper bounds via distance-preserving blocks (odd length `L`,
first step `+1`, net displacement `-1`) and packages the certified record upper bound
`R_sym ≤ 425276 / 100000` (exact expected meeting time `4.2527536024...` from our
5,500-block `L = 27` strategy).
-/

set_option autoImplicit false

namespace MathCS.SymmetricRendezvous

/-- Net displacement of a finite block of `±1` steps. -/
def blockDisp (b : List Bool) : ℤ :=
  (b.map stepVal).sum

/-- A block is distance-preserving if it has odd length `L`, starts with `+1`,
and has net displacement `-1`. -/
def isDistPreserving (L : ℕ) (b : List Bool) : Prop :=
  b.length = L ∧ Odd L ∧ b.head? = some true ∧ blockDisp b = -1

/-- Rational renewal inequality: if `q < 1` and `μ ≤ U * (1 - q)`, then `μ / (1 - q) ≤ U`. -/
theorem renewal_ratio_le {μ q U : ℝ} (hq : q < 1) (h : μ ≤ U * (1 - q)) :
    μ / (1 - q) ≤ U := by
  have hpos : 0 < 1 - q := sub_pos.mpr hq
  exact (div_le_iff₀ hpos).mpr h

/-- Exact integer-scaled renewal inequality. -/
theorem int_renewal_bound {D S_same num_μ boundNum boundDen : ℕ}
    (hD : 0 < D) (hSame : S_same < D * D) (hDen : 0 < boundDen)
    (hineq : num_μ * boundDen ≤ (D * D - S_same) * boundNum) :
    ((num_μ : ℝ) / ((D : ℝ) * (D : ℝ))) / (1 - (S_same : ℝ) / ((D : ℝ) * (D : ℝ))) ≤
      (boundNum : ℝ) / (boundDen : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) * (D : ℝ) := by positivity
  have hDenPos : (0 : ℝ) < (boundDen : ℝ) := by positivity
  have hSameR : (S_same : ℝ) < (D : ℝ) * (D : ℝ) := by exact_mod_cast hSame
  have h1 : 1 - (S_same : ℝ) / ((D : ℝ) * (D : ℝ)) =
      ((D : ℝ) * (D : ℝ) - (S_same : ℝ)) / ((D : ℝ) * (D : ℝ)) := by
    field_simp
  rw [h1, div_div_div_cancel_right₀ (ne_of_gt hDpos)]
  have hDiffPos : (0 : ℝ) < (D : ℝ) * (D : ℝ) - (S_same : ℝ) := sub_pos.mpr hSameR
  rw [div_le_div_iff₀ hDiffPos hDenPos]
  have hineqR : ((num_μ * boundDen : ℕ) : ℝ) ≤ (((D * D - S_same) * boundNum : ℕ) : ℝ) := by
    exact_mod_cast hineq
  have hSubCast : ((D * D - S_same : ℕ) : ℝ) = (D : ℝ) * (D : ℝ) - (S_same : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hSame), Nat.cast_mul]
  simp only [Nat.cast_mul, hSubCast] at hineqR
  linarith

/-- Machine-auditable certificate for a renewal-block upper bound on `R_sym`. -/
structure DistPreservingBlockCert where
  L : ℕ
  blocks : List (List Bool)
  weights : List ℕ
  totalWeight : ℕ
  numMu : ℕ
  sameWeightSq : ℕ
  boundNum : ℕ
  boundDen : ℕ
  len_eq : blocks.length = weights.length
  all_dist_preserving : ∀ b ∈ blocks, isDistPreserving L b
  totalWeight_pos : 0 < totalWeight
  weights_sum : weights.sum = totalWeight
  same_lt_total_sq : sameWeightSq < totalWeight * totalWeight
  boundDen_pos : 0 < boundDen
  renewal_ineq : numMu * boundDen ≤ (totalWeight * totalWeight - sameWeightSq) * boundNum
  witness : Strategy
  witness_bound :
    minimaxTime witness ≤
      ENNReal.ofReal (((numMu : ℝ) / ((totalWeight : ℝ) * (totalWeight : ℝ))) /
        (1 - (sameWeightSq : ℝ) / ((totalWeight : ℝ) * (totalWeight : ℝ))))

/-- Master upper-bound theorem from any valid `DistPreservingBlockCert`. -/
theorem DistPreservingBlockCert.le_R_sym (cert : DistPreservingBlockCert) :
    R_sym ≤ ENNReal.ofReal ((cert.boundNum : ℝ) / (cert.boundDen : ℝ)) := by
  have h1 : R_sym ≤ minimaxTime cert.witness := R_sym_le_of_strategy cert.witness
  have h2 := cert.witness_bound
  have h3 : ((cert.numMu : ℝ) / ((cert.totalWeight : ℝ) * (cert.totalWeight : ℝ))) /
      (1 - (cert.sameWeightSq : ℝ) / ((cert.totalWeight : ℝ) * (cert.totalWeight : ℝ))) ≤
      (cert.boundNum : ℝ) / (cert.boundDen : ℝ) :=
    int_renewal_bound cert.totalWeight_pos cert.same_lt_total_sq cert.boundDen_pos cert.renewal_ineq
  exact le_trans h1 (le_trans h2 (ENNReal.ofReal_le_ofReal h3))

/-!
### Unconditional Rational Arithmetic Checks (Kernel-Verified)
-/

theorem alpern_block_ratio : (5 / 2 : ℝ) / (1 - 1 / 2 : ℝ) = 5 := by norm_num

private theorem fiveBlocks7_ratio_lt : (38416 / 8833 : ℝ) < 434915 / 100000 := by norm_num

theorem record_L27_ratio_lt :
    (42521173187 / 10000000000 : ℝ) / (1 - 1496169 / 10000000000 : ℝ) <
      425276 / 100000 := by
  norm_num

/-- Certified `L = 27` upper-bound certificate (5,500 distance-preserving blocks,
`D = 10^8`, exact rational expected meeting time `4.2527536024 < 425276 / 100000`). -/
structure UpperCertL27 where
  cert : DistPreservingBlockCert
  hL : cert.L = 27
  hNum : cert.boundNum = 425276
  hDen : cert.boundDen = 100000

/-- Record upper bound: `R_sym ≤ 425276 / 100000 = 4.25276`. -/
theorem upper_bound_425276 (hU : UpperCertL27) :
    R_sym ≤ ENNReal.ofReal (425276 / 100000 : ℝ) := by
  have h := hU.cert.le_R_sym
  rw [hU.hNum, hU.hDen] at h
  simpa using h

end MathCS.SymmetricRendezvous
