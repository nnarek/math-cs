module

public import MathCS.SymmetricRendezvous.ProblemStatement
public import Mathlib.Tactic

@[expose] public section

/-!
# Upper Bounds for Alpern's Symmetric Rendezvous Problem

Formalizes renewal-block upper bounds via distance-preserving blocks (odd length `L`,
first step `+1`, net displacement `-1`) over the general Borel `MixedStrategy` model,
together with kernel-verified exact rational inequalities for:
- Alpern (1995) 3-step block: `E = 5`
- 5-block length-7 strategy: `E = 38416 / 8833 ≈ 4.349145`
- 2,791-block length-25 strategy (`Scripts/strategy_L25_42537.docx`):
  `E = 17009188893797840490839420 / 3998679881097536815673024 ≈ 4.253701071247 < 4.25371`
- 5,500-block length-27 strategy (`Scripts/strategy_L27_425275.docx`):
  `E = 17008469277751418912276166 / 3999401532588357324254660 ≈ 4.252753603048 < 4.25276`

## Verification Status
- Algebraic renewal inequalities (`renewal_ratio_le`, `int_renewal_bound`,
  `int_renewal_bound_four`, `DistPreservingBlockCert.le_R_sym`) and all exact rational
  ratio comparisons below are proved **unconditionally** in Lean 4 (zero `sorry`, zero
  custom axioms, zero `native_decide`).
- The 5,500-block `L = 27` expected meeting time `sumMu4 / (4 * D² - sumQ4)` is verified
  **externally** in exact 128-bit integer arithmetic (`__int128`) across all
  `5500² = 30,250,000` pairs and all 4 orientations; `UpperCertL27` packages the
  resulting strategy existence as an explicit hypothesis pending Lean-kernel replay.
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

/-- Exact integer-scaled renewal inequality (denominator `D²`). -/
theorem int_renewal_bound {D S_same num_μ boundNum boundDen : ℕ}
    (hD : 0 < D) (hSame : S_same < D * D) (hDen : 0 < boundDen)
    (hineq : num_μ * boundDen ≤ (D * D - S_same) * boundNum) :
    ((num_μ : ℝ) / ((D : ℝ) * (D : ℝ))) / (1 - (S_same : ℝ) / ((D : ℝ) * (D : ℝ))) ≤
      (boundNum : ℝ) / (boundDen : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) * (D : ℝ) := by positivity
  have hDenPos : (0 : ℝ) < (boundDen : ℝ) := by positivity
  have hSameR : (S_same : ℝ) < (D : ℝ) * (D : ℝ) := by
    have h : (S_same : ℝ) < ((D * D : ℕ) : ℝ) := Nat.cast_lt.mpr hSame
    simpa [Nat.cast_mul] using h
  have h1 : 1 - (S_same : ℝ) / ((D : ℝ) * (D : ℝ)) =
      ((D : ℝ) * (D : ℝ) - (S_same : ℝ)) / ((D : ℝ) * (D : ℝ)) := by
    field_simp
  rw [h1, div_div_div_cancel_right₀ (ne_of_gt hDpos)]
  have hDiffPos : (0 : ℝ) < (D : ℝ) * (D : ℝ) - (S_same : ℝ) := sub_pos.mpr hSameR
  rw [div_le_div_iff₀ hDiffPos hDenPos]
  have hineqR : ((num_μ * boundDen : ℕ) : ℝ) ≤ (((D * D - S_same) * boundNum : ℕ) : ℝ) :=
    Nat.cast_le.mpr hineq
  have hSubCast : ((D * D - S_same : ℕ) : ℝ) = (D : ℝ) * (D : ℝ) - (S_same : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hSame), Nat.cast_mul]
  simp only [Nat.cast_mul, hSubCast] at hineqR
  linarith

/-- Exact 4-orientation integer-scaled renewal inequality (denominator `4 * D²`):
if `μ = sumMu4 / (4 D²)` and `q = sumQ4 / (4 D²)` with `sumQ4 < 4 D²`, then
`sumMu4 * boundDen ≤ (4 D² - sumQ4) * boundNum` implies `μ / (1 - q) ≤ boundNum / boundDen`. -/
theorem int_renewal_bound_four {D sumQ4 sumMu4 boundNum boundDen : ℕ}
    (hD : 0 < D) (hQ : sumQ4 < 4 * (D * D)) (hDen : 0 < boundDen)
    (hineq : sumMu4 * boundDen ≤ (4 * (D * D) - sumQ4) * boundNum) :
    ((sumMu4 : ℝ) / (4 * ((D : ℝ) * (D : ℝ)))) /
      (1 - (sumQ4 : ℝ) / (4 * ((D : ℝ) * (D : ℝ)))) ≤
      (boundNum : ℝ) / (boundDen : ℝ) := by
  have hDpos : (0 : ℝ) < 4 * ((D : ℝ) * (D : ℝ)) := by positivity
  have hDenPos : (0 : ℝ) < (boundDen : ℝ) := by positivity
  have hQR : (sumQ4 : ℝ) < 4 * ((D : ℝ) * (D : ℝ)) := by
    have h : (sumQ4 : ℝ) < ((4 * (D * D) : ℕ) : ℝ) := Nat.cast_lt.mpr hQ
    simpa [Nat.cast_mul] using h
  have h1 : 1 - (sumQ4 : ℝ) / (4 * ((D : ℝ) * (D : ℝ))) =
      (4 * ((D : ℝ) * (D : ℝ)) - (sumQ4 : ℝ)) / (4 * ((D : ℝ) * (D : ℝ))) := by
    field_simp
  rw [h1, div_div_div_cancel_right₀ (ne_of_gt hDpos)]
  have hDiffPos : (0 : ℝ) < 4 * ((D : ℝ) * (D : ℝ)) - (sumQ4 : ℝ) := sub_pos.mpr hQR
  rw [div_le_div_iff₀ hDiffPos hDenPos]
  have hineqR : ((sumMu4 * boundDen : ℕ) : ℝ) ≤
      (((4 * (D * D) - sumQ4) * boundNum : ℕ) : ℝ) :=
    Nat.cast_le.mpr hineq
  have hSubCast : ((4 * (D * D) - sumQ4 : ℕ) : ℝ) =
      4 * ((D : ℝ) * (D : ℝ)) - (sumQ4 : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hQ)]
    push_cast; ring
  simp only [Nat.cast_mul, hSubCast] at hineqR
  linarith

/-- Machine-auditable certificate for a 4-orientation renewal-block upper bound on `R_sym`.
Because `witness` is a general Borel `MixedStrategy` (not a finite list of paths),
i.i.d. infinite renewal strategies inhabit this type. -/
structure DistPreservingBlockCert where
  L : ℕ
  blocks : List (List Bool)
  weights : List ℕ
  totalWeight : ℕ
  sumMu4 : ℕ
  sumQ4 : ℕ
  boundNum : ℕ
  boundDen : ℕ
  len_eq : blocks.length = weights.length
  all_dist_preserving : ∀ b ∈ blocks, isDistPreserving L b
  totalWeight_pos : 0 < totalWeight
  weights_sum : weights.sum = totalWeight
  sumQ4_lt_four_total_sq : sumQ4 < 4 * (totalWeight * totalWeight)
  boundDen_pos : 0 < boundDen
  renewal_ineq : sumMu4 * boundDen ≤ (4 * (totalWeight * totalWeight) - sumQ4) * boundNum
  witness : MixedStrategy
  witness_bound :
    symmExpectedTime witness ≤
      ENNReal.ofReal
        (((sumMu4 : ℝ) / (4 * ((totalWeight : ℝ) * (totalWeight : ℝ)))) /
          (1 - (sumQ4 : ℝ) / (4 * ((totalWeight : ℝ) * (totalWeight : ℝ)))))

/-- Master upper-bound theorem from any valid `DistPreservingBlockCert`. -/
theorem DistPreservingBlockCert.le_R_sym (cert : DistPreservingBlockCert) :
    R_sym ≤ ENNReal.ofReal ((cert.boundNum : ℝ) / (cert.boundDen : ℝ)) := by
  have h1 : R_sym ≤ symmExpectedTime cert.witness := R_sym_le_of_strategy cert.witness
  have h2 := cert.witness_bound
  have h3 := int_renewal_bound_four cert.totalWeight_pos cert.sumQ4_lt_four_total_sq
    cert.boundDen_pos cert.renewal_ineq
  exact le_trans h1 (le_trans h2 (ENNReal.ofReal_le_ofReal h3))

/-!
### Unconditional Rational Arithmetic Checks (Kernel-Verified)
-/

theorem alpern_block_ratio : (5 / 2 : ℝ) / (1 - 1 / 2 : ℝ) = 5 := by norm_num

theorem fiveBlocks7_ratio_eq :
    (2401 / 625 : ℝ) / (1 - 1167 / 10000 : ℝ) = 38416 / 8833 := by norm_num

theorem fiveBlocks7_ratio_lt : (38416 / 8833 : ℝ) < 434915 / 100000 := by norm_num

/-- Exact `__int128`-verified rational for the 2,791-block `L = 25` strategy
(`Scripts/strategy_L25_42537.docx`, `D = 1000000000015`): `4.253701071247... < 4.25371`. -/
theorem record_L25_exact_bound :
    4 * (1000000000015 : ℕ) * 1000000000015 - 1320119022463184327876 =
      3998679881097536815673024 ∧
    (17009188893797840490839420 / 3998679881097536815673024 : ℝ) < 425371 / 100000 := by
  constructor <;> norm_num

/-- Exact `__int128`-verified rational for the 5,500-block `L = 27` strategy
(`Scripts/strategy_L27_425275.docx`, `D = 1000000000006`, all positive weights,
all starting `+`, all net displacement `-1`, `0` unmet `(-,+)` pairs):
`17008469277751418912276166 / 3999401532588357324254660 ≈ 4.252753603048 < 4.25276`. -/
theorem record_L27_exact_bound :
    4 * (1000000000006 : ℕ) * 1000000000006 - 598467459642675745484 =
      3999401532588357324254660 ∧
    (17008469277751418912276166 / 3999401532588357324254660 : ℝ) < 425276 / 100000 := by
  constructor <;> norm_num

theorem record_L27_ratio_lt :
    (42521173194 / 10000000000 : ℝ) / (1 - 1496169 / 10000000000 : ℝ) <
      425276 / 100000 := by
  norm_num

/-- External-certificate hypothesis for the 5,500-block `L = 27` renewal strategy
(`Scripts/strategy_L27_425275.docx`, `D = 1000000000006`, independently verified in exact
`__int128` arithmetic outside Lean to achieve
`17008469277751418912276166 / 3999401532588357324254660 ≈ 4.252753603048 < 425276 / 100000`).
Note: this certificate is not yet replayed inside the Lean 4 kernel. -/
structure UpperCertL27 where
  cert : DistPreservingBlockCert
  hL : cert.L = 27
  hNum : cert.boundNum = 425276
  hDen : cert.boundDen = 100000

/-- Conditional upper bound: `R_sym ≤ 425276 / 100000 = 4.25276` given `UpperCertL27`. -/
theorem upper_bound_425276 (hU : UpperCertL27) :
    R_sym ≤ ENNReal.ofReal (425276 / 100000 : ℝ) := by
  have h := hU.cert.le_R_sym
  rw [hU.hNum, hU.hDen] at h
  simpa using h

end MathCS.SymmetricRendezvous
