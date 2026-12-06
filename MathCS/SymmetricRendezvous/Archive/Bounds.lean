import MathCS.SymmetricRendezvous.ProblemStatement
import MathCS.SymmetricRendezvous.UpperBounds
import MathCS.SymmetricRendezvous.LowerBounds

/-!
# Summary Bounds and Open-Problem Status for Symmetric Rendezvous on the Line

This file brings together the unconditionally proved upper and lower bounds and cleanly states the
best known computer-assisted literature bounds and the open `4.25` conjecture:

1. **Unconditional Self-Contained Bounds (Zero `sorry`, Zero Axioms)**:
   * Lower bound: `55 / 16 = 3.4375` (via horizon-4 truncation + 1-square SOS certificate
     `(3x - y)² / 16 ≥ 0`, strictly beating Alpern–Gal's asymmetric optimum `R_asym = 13 / 4 = 3.25`).
   * Upper bound: `38416 / 8833 ≈ 4.349145 < 4.35` (via our kernel-verified 5-block length-7
     distance-preserving strategy, beating Alpern `5.0`, Anderson–Essegaier `4.5678`, Baston
     `4.4182`, and Uthaisombut `4.3931`).
2. **Best Known Peer-Reviewed Literature Bounds (`HanDuVeraZuluagaBounds`)**:
   * Q. Han, D. Du, J. Vera, and L. F. Zuluaga (*Operations Research* 56(3):772–782, 2008) proved
     using absorbing Markov chains, fractional quadratic programming, and semidefinite programming:
       `4.1520 ≤ R_sym ≤ 4.2574`.
3. **Open Conjecture (`AlpernHanConjecture`)**:
   * The exact value of `R_sym` remains one of the most famous open problems in search theory.
     Han–Du–Vera–Zuluaga (2008) conjectured that `R_sym = 17 / 4 = 4.25` (approached asymptotically
     by `n`-Markovian strategies as `n → ∞`).
-/

open scoped ENNReal

namespace SymmetricRendezvous

/-- Numerical sanity check: our unconditional lower bound strictly beats `R_asym = 3.25` and our
unconditional upper bound strictly beats Uthaisombut (`4.3931`) and `4.35`. -/
theorem unconditional_interval_comparison :
    (13 : ℝ) / 4 < (55 : ℝ) / 16 ∧
    (55 : ℝ) / 16 < (38416 : ℝ) / 8833 ∧
    (38416 : ℝ) / 8833 < (435 : ℝ) / 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/--
**Han–Du–Vera–Zuluaga (2008) Best Known Peer-Reviewed Bounds**:
`4.1520 ≤ R_sym ≤ 4.2574` (proved via large-scale SDP relaxations and `n`-Markovian absorbing
Markov chains in *Operations Research* 56(3):772–782, 2008).
Isolated cleanly as a proposition rather than hidden behind `sorry`.
-/
def HanDuVeraZuluagaBounds : Prop :=
  ENNReal.ofReal ((4152 : ℝ) / 1000) ≤ R_sym ∧
  R_sym ≤ ENNReal.ofReal ((42574 : ℝ) / 10000)

/--
**Open Conjecture (Han–Du–Vera–Zuluaga, 2008)**:
The exact symmetric rendezvous value on the line is `R_sym = 17 / 4 = 4.25`.
-/
def AlpernHanConjecture : Prop :=
  R_sym = ENNReal.ofReal ((17 : ℝ) / 4)

/-- The conjectured value `4.25` lies strictly inside both our unconditional interval
`[55/16, 38416/8833]` and the Han–Du–Vera–Zuluaga interval `[4.1520, 4.2574]`. -/
theorem conjecture_inside_intervals :
    (55 : ℝ) / 16 < (17 : ℝ) / 4 ∧
    (17 : ℝ) / 4 < (38416 : ℝ) / 8833 ∧
    (4152 : ℝ) / 1000 < (17 : ℝ) / 4 ∧
    (17 : ℝ) / 4 < (42574 : ℝ) / 10000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Conditional implication: if `AlpernHanConjecture` holds, then `HanDuVeraZuluagaBounds` holds. -/
theorem hdvz_of_conjecture (h : AlpernHanConjecture) : HanDuVeraZuluagaBounds := by
  rw [HanDuVeraZuluagaBounds, h]
  constructor
  · exact ENNReal.ofReal_le_ofReal (by norm_num)
  · exact ENNReal.ofReal_le_ofReal (by norm_num)

end SymmetricRendezvous
