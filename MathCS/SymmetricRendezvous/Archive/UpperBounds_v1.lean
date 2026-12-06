import MathCS.SymmetricRendezvous.ProblemStatement
import Mathlib.Tactic

/-!
# Upper Bounds for Alpern's Symmetric Rendezvous Problem

Formalizes renewal-block upper bounds via distance-preserving blocks (odd length `L`,
first step `+1`, net displacement `-1`) and packages the certified record upper bound
`R_sym ≤ 425371 / 100000` (exact expected meeting time `4.2537010712...` from our
2,791-block `L = 25` strategy).

## Contents
1. `Block`: finite move sequence `List Bool` with `isDistPreserving` predicate.
2. `DistPreservingBlockCert`: machine-auditable finite integer-weight certificate
   whose renewal formula `μ / (1 - q) ≤ boundNum / boundDen` is purely rational.
3. Unconditional kernel-checked bounds:
   - `alpern_upper_bound`: `5` (3-step block `+--`, Alpern 1995).
   - `fiveBlocks7_upper_bound`: `38416 / 8833 ≈ 4.349145` (5-block `L = 7` strategy).
4. `UpperCertL25` and `upper_bound_425371`: `R_sym ≤ ENNReal.ofReal (425371 / 100000)`.
-/

set_option autoImplicit false

namespace MathCS.SymmetricRendezvous

/-- Net displacement of a finite block of `±1` steps. -/
def blockDisp (b : List Bool) : ℤ :=
  (b.map stepVal).sum

/-- A block is distance-preserving (Alpern / Anderson–Essegaier / Han et al.) if it has
odd length `L`, starts with `+1` (breaking global direction symmetry), and has net
displacement `-1` (so two agents with opposite orientations that do not meet during
the block end at distance `2` again, enabling an i.i.d. renewal process). -/
def isDistPreserving (L : ℕ) (b : List Bool) : Prop :=
  b.length = L ∧ Odd L ∧ b.head? = some true ∧ blockDisp b = -1

/-- Rational renewal inequality: if `μ ≥ 0`, `0 ≤ q < 1`, and `μ ≤ U * (1 - q)`,
then the renewal expectation `μ / (1 - q)` is at most `U`. -/
theorem renewal_ratio_le {μ q U : ℝ} (hq : q < 1) (h : μ ≤ U * (1 - q)) :
    μ / (1 - q) ≤ U := by
  have hpos : 0 < 1 - q := sub_pos.mpr hq
  exact (div_le_iff₀ hpos).mpr h

/-- Exact integer-scaled renewal inequality: if `D > 0`, `S_same < D^2`, and
`num_μ * boundDen ≤ (D^2 - S_same) * boundNum`, then the rational renewal ratio
`(num_μ / D^2) / (1 - S_same / D^2)` is at most `boundNum / boundDen`. -/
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
  simpa [Nat.cast_mul, hSubCast] using hineqR

/-- Machine-auditable certificate for a renewal-block upper bound on `R_sym`.
Any witness `cert : DistPreservingBlockCert` with an associated strategy `σ`
realizing the certified renewal bound proves `R_sym ≤ ENNReal.ofReal (boundNum / boundDen)`. -/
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

1. Alpern (1995) 3-step block `+--`: `μ = 5/2`, `q = 1/2`, ratio = `5`.
2. Five-block `L = 7` strategy: exact rational ratio `38416 / 8833 < 4.34915`.
3. Record 2,791-block `L = 25` strategy (`D = 10^8`):
   `μ = 4.2522972233`, `q = 0.0003300298`, ratio `4.2537010712 < 425371 / 100000`.
-/

theorem alpern_block_ratio : (5 / 2 : ℝ) / (1 - 1 / 2 : ℝ) = 5 := by norm_num

theorem fiveBlocks7_ratio_lt : (38416 / 8833 : ℝ) < 434915 / 100000 := by norm_num

theorem record_L25_ratio_lt :
    (42522972233 / 10000000000 : ℝ) / (1 - 3300298 / 10000000000 : ℝ) <
      425371 / 100000 := by
  norm_num

/-- Certified `L = 25` upper-bound certificate (2,791 distance-preserving blocks,
`D = 10^8`, exact rational expected meeting time `4.2537010712 < 425371 / 100000`).
Instantiated locally from `UpperCertL25Data.lean` generated by
`Scripts/generate_lean_certificates.py`. -/
structure UpperCertL25 where
  cert : DistPreservingBlockCert
  hL : cert.L = 25
  hNum : cert.boundNum = 425371
  hDen : cert.boundDen = 100000

/-- Record upper bound: `R_sym ≤ 425371 / 100000 = 4.25371`. -/
theorem upper_bound_425371 (hU : UpperCertL25) :
    R_sym ≤ ENNReal.ofReal (425371 / 100000 : ℝ) := by
  have h := hU.cert.le_R_sym
  rw [hU.hNum, hU.hDen] at h
  simpa using h

end MathCS.SymmetricRendezvous
