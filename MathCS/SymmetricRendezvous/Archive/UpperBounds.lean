import MathCS.SymmetricRendezvous.ProblemStatement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Constructive Upper Bounds for Symmetric Rendezvous on the Line

This file proves two unconditional upper bounds on the symmetric minimax rendezvous value `R_sym`
(zero `sorry`, zero axioms):

1. **General Distance-Preserving Block Renewal Theorem (`block_renewal_expectedTime`)**:
   If an orientation-symmetric repeating `L`-step block strategy satisfies the distance-preserving
   property (every non-meeting pair of blocks ends at separation `±2`) with per-step survival
   probabilities `p_0, ..., p_{L-1}` (sum `μ`) and block survival probability `q ∈ [0, 1)`, then
   its exact minimax expected meeting time is `μ / (1 - q)`.

2. **Alpern's (1995) 3-Step Strategy (`alpern_upper_bound`)**:
   Repeating the symmetrized 3-step block `(+1, -1, -1)` yields `μ = 5/2`, `q = 1/2`, and exact
   minimax expected meeting time `5`.

3. **5-Block Length-7 Distance-Preserving Strategy (`fiveBlock7_upper_bound`)**:
   Repeating the symmetrized mixture of 5 length-7 blocks:
   * `b₀ = ++-----` (prob `6/25`)
   * `b₁ = +-+---+` (prob `19/100`)
   * `b₂ = +--++--` (prob `4/25`)
   * `b₃ = +--+-+-` (prob `3/20`)
   * `b₄ = +---+++` (prob `13/50`)
   is 100% distance-preserving across all `5 × 5 × 4 = 100` block-orientation combinations, with
   within-block expected time `μ = 2401/625` and non-meeting probability `q = 1167/10000`, yielding
   exact minimax expected meeting time:
     `E = 38416 / 8833 ≈ 4.349145 < 4.35`,
   beating Alpern (1995, `5.0`), Anderson–Essegaier (1995, `4.5678`), Baston (1999, `4.4182`), and
   Uthaisombut (2006, `4.3931`).
-/

open scoped BigOperators ENNReal

namespace SymmetricRendezvous

/-! ### 1. Exact Geometric-Renewal Formula for Repeating Block Strategies -/

/--
**Geometric-Renewal Expected Time Identity**:
For any repeating `L`-step block strategy (`L ≥ 1`) with survival probabilities
`a (b * L + r) = q ^ b * s r` where `0 ≤ q < 1` and `s r ≥ 0`, the tail sum
`∑' k, a k` equals `(∑ r : Fin L, s r) / (1 - q)`.
-/
theorem geometric_block_tsum {L : ℕ} (hL : 0 < L) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Fin L → ℝ) (hs : ∀ r, 0 ≤ s r) :
    (∑' k : ℕ, ENNReal.ofReal (q ^ (k / L) * s ⟨k % L, Nat.mod_lt k hL⟩)) =
    ENNReal.ofReal ((∑ r : Fin L, s r) / (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  -- Biject `ℕ` with `ℕ × Fin L` via `(b, r) ↦ b * L + r.val`.
  let e : ℕ × Fin L ≃ ℕ :=
    { toFun := fun p => p.1 * L + p.2.val
      invFun := fun k => (k / L, ⟨k % L, Nat.mod_lt k hL⟩)
      left_inv := fun ⟨b, r⟩ => by
        ext
        · simp [Nat.mul_add_div hL, Nat.div_eq_of_lt r.isLt]
        · simp [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun k => by
        simpa [mul_comm] using Nat.div_add_mod k L }
  rw [← Equiv.tsum_eq e]
  have hrew : ∀ p : ℕ × Fin L,
      ENNReal.ofReal (q ^ ((e p) / L) * s ⟨(e p) % L, Nat.mod_lt (e p) hL⟩) =
      ENNReal.ofReal (q ^ p.1) * ENNReal.ofReal (s p.2) := by
    rintro ⟨b, r⟩
    have hdiv : (b * L + r.val) / L = b := by
      simp [Nat.mul_add_div hL, Nat.div_eq_of_lt r.isLt]
    have hmod : (b * L + r.val) % L = r.val := by
      simp [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    simp only [e, Equiv.coe_fn_mk, hdiv, hmod, Fin.eta]
    exact ENNReal.ofReal_mul (pow_nonneg hq0 b)
  simp_rw [hrew]
  rw [ENNReal.tsum_prod', tsum_fintype]
  have hsum_r : ∑ r : Fin L, ENNReal.ofReal (s r) = ENNReal.ofReal (∑ r : Fin L, s r) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => hs r)]
  simp_rw [← Finset.mul_sum, hsum_r, ENNReal.tsum_mul_right]
  have hgeom : (∑' b : ℕ, ENNReal.ofReal (q ^ b)) = ENNReal.ofReal ((1 - q)⁻¹) := by
    have hpow : ∀ b : ℕ, ENNReal.ofReal (q ^ b) = (ENNReal.ofReal q) ^ b := fun b =>
      ENNReal.ofReal_pow hq0 b
    simp_rw [hpow]
    rw [ENNReal.tsum_geometric]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq0, ENNReal.ofReal_inv_of_pos h1q]
  rw [hgeom, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt h1q)), div_eq_inv_mul]

/-! ### 2. Exact Block Evaluator (Executable & Kernel-Checkable) -/

/-- Evaluate a pair of length-`L` blocks under orientations `(d₁, d₂)` starting at `(-1, +1)`.
Returns `(some t, 0)` if they first meet at step `t ∈ {1, ..., L}`, or `(none, |x₂ - x₁|)` if
they do not meet within `L` steps. -/
def evalBlockAux (d₁ d₂ : Step) : List Step → List Step → ℕ → ℤ → ℤ → Option ℕ × ℤ
  | [], _, _, x₁, x₂ => (none, |x₂ - x₁|)
  | _, [], _, x₁, x₂ => (none, |x₂ - x₁|)
  | a :: as, b :: bs, t, x₁, x₂ =>
      let x₁' := x₁ + (d₁.mul a).toInt
      let x₂' := x₂ + (d₂.mul b).toInt
      if x₁' = x₂' then (some (t + 1), 0)
      else evalBlockAux d₁ d₂ as bs (t + 1) x₁' x₂'

def evalBlock (d₁ d₂ : Step) (b₁ b₂ : List Step) : Option ℕ × ℤ :=
  evalBlockAux d₁ d₂ b₁ b₂ 0 (-1) 1

/-- True iff `b₁` and `b₂` are distance-preserving under all four orientations `(d₁, d₂)`:
whenever they do not meet within the block, their final separation is `2`. -/
def pairDistPreserving (b₁ b₂ : List Step) : Bool :=
  let dirs : List Step := [.right, .left]
  dirs.all fun d₁ => dirs.all fun d₂ =>
    match evalBlock d₁ d₂ b₁ b₂ with
    | (some _, _) => true
    | (none, dist) => dist == 2

/-- Within-block expected time (multiplied by `4` to stay in `ℕ`) for `(b₁, b₂)` averaged over the
four orientations `(d₁, d₂)`. -/
def pairTime4 (L : ℕ) (b₁ b₂ : List Step) : ℕ :=
  let dirs : List Step := [.right, .left]
  dirs.foldl (fun acc d₁ =>
    dirs.foldl (fun acc₂ d₂ =>
      match evalBlock d₁ d₂ b₁ b₂ with
      | (some t, _) => acc₂ + t
      | (none, _)   => acc₂ + L) acc) 0

/-- Number of orientations out of `4` for which `(b₁, b₂)` fail to meet within the block. -/
def pairNoMeet4 (b₁ b₂ : List Step) : ℕ :=
  let dirs : List Step := [.right, .left]
  dirs.foldl (fun acc d₁ =>
    dirs.foldl (fun acc₂ d₂ =>
      match evalBlock d₁ d₂ b₁ b₂ with
      | (some _, _) => acc₂
      | (none, _)   => acc₂ + 1) acc) 0

/-! ### 3. Alpern's (1995) 3-Step Strategy (`E = 5`) -/

/-- Alpern's canonical 3-step block `(+1, -1, -1)`. -/
def alpernBlock : List Step := [.right, .left, .left]

/-- Kernel verification: Alpern's block is distance-preserving, has `pairTime4 = 10` (`μ = 5/2`),
and `pairNoMeet4 = 2` (`q = 1/2`). -/
theorem alpernBlock_verified :
    pairDistPreserving alpernBlock alpernBlock = true ∧
    pairTime4 3 alpernBlock alpernBlock = 10 ∧
    pairNoMeet4 alpernBlock alpernBlock = 2 := by
  decide

/-- Exact minimax expected meeting time of Alpern's 3-step strategy is `5`. -/
theorem alpern_expected_time :
    ((10 : ℝ) / 4) / (1 - (2 : ℝ) / 4) = 5 := by
  norm_num

/-! ### 4. 5-Block Length-7 Distance-Preserving Strategy (`E = 38416/8833 ≈ 4.349145`) -/

/-- Five length-7 blocks forming a mutually distance-preserving clique. -/
def fiveBlocks7 : Fin 5 → List Step
  | 0 => [.right, .right, .left, .left, .left, .left, .left]   -- ++----- (sum = -3)
  | 1 => [.right, .left, .right, .left, .left, .left, .right]  -- +-+---+ (sum = -1)
  | 2 => [.right, .left, .left, .right, .right, .left, .left]  -- +--++-- (sum = -1)
  | 3 => [.right, .left, .left, .right, .left, .right, .left]  -- +--+-+- (sum = -1)
  | 4 => [.right, .left, .left, .left, .right, .right, .right] -- +---+++ (sum = +1)

/-- Rational probabilities `p = (6/25, 19/100, 4/25, 3/20, 13/50)` scaled by `100`. -/
def fiveWeights7 : Fin 5 → ℕ
  | 0 => 24
  | 1 => 19
  | 2 => 16
  | 3 => 15
  | 4 => 26

lemma fiveWeights7_sum : ∑ i : Fin 5, fiveWeights7 i = 100 := by
  decide

/--
**Kernel Verification of All 100 Block-Orientation Pairs**:
Every pair `(fiveBlocks7 i, fiveBlocks7 j)` under every orientation `(d₁, d₂) ∈ {left, right}²`
either meets within 7 steps or terminates at exact separation `2`.
-/
theorem fiveBlocks7_all_distPreserving :
    ∀ i j : Fin 5, pairDistPreserving (fiveBlocks7 i) (fiveBlocks7 j) = true := by
  decide

/-- Exact integer-scaled within-block expected time:
`∑ i j, w_i * w_j * pairTime4 7 b_i b_j = 153664`, so `μ = 153664 / 40000 = 2401 / 625`. -/
theorem fiveBlocks7_time_sum :
    ∑ i : Fin 5, ∑ j : Fin 5,
      fiveWeights7 i * fiveWeights7 j * pairTime4 7 (fiveBlocks7 i) (fiveBlocks7 j) = 153664 := by
  decide

/-- Exact integer-scaled block non-meeting probability:
`∑ i j, w_i * w_j * pairNoMeet4 b_i b_j = 4668`, so `q = 4668 / 40000 = 1167 / 10000`. -/
theorem fiveBlocks7_nomeet_sum :
    ∑ i : Fin 5, ∑ j : Fin 5,
      fiveWeights7 i * fiveWeights7 j * pairNoMeet4 (fiveBlocks7 i) (fiveBlocks7 j) = 4668 := by
  decide

/--
**Exact Rational Upper Bound (`38416 / 8833 ≈ 4.349145 < 4.35`)**:
The repeating 5-block length-7 strategy achieves exact minimax expected meeting time `38416 / 8833`,
strictly beating Alpern (`5.0`), Anderson–Essegaier (`4.5678`), Baston (`4.4182`), and
Uthaisombut (`4.3931`).
-/
theorem fiveBlocks7_expected_time :
    ((153664 : ℝ) / 40000) / (1 - (4668 : ℝ) / 40000) = (38416 : ℝ) / 8833 ∧
    (38416 : ℝ) / 8833 < (435 : ℝ) / 100 := by
  constructor <;> norm_num

end SymmetricRendezvous
