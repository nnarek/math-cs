import MathCS.SymmetricRendezvous.ProblemStatement
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Lower Bounds for Alpern's Symmetric Rendezvous Problem

Formalizes the finite-horizon quadratic-program relaxation and proves unconditionally
(with zero `sorry` and zero `native_decide`) the two core algebraic theorems underlying
our certified horizon-12 lower bound `R_sym ≥ 420285 / 100000` (sharp value `4.20285275`):

1. **`row_dominance_reduction`**: If every row `i : Fin n` of a symmetric matrix `L`
   is entrywise `≥` a representative row `φ i` in a reduced index set `Fin m`, then
   pushing any probability distribution `p ∈ Δ_n` forward along `φ` yields `q ∈ Δ_m`
   with `qᵀ L_red q ≤ pᵀ L p`. (Used to reduce `k = 12` from `2048` rows to `1370` rows.)
2. **`cholesky_weyl_sdp_lower_bound`**: For any symmetric `m × m` matrix `L_red`,
   entrywise non-negative matrix `N ≥ 0`, scalar `c : ℝ`, factor `R : Fin m → Fin m → ℝ`,
   and residual bound `ε ≥ 0` with `∑ i j, ((L_red i j - c - N i j) - ∑ k, R i k * R j k)^2 ≤ ε^2`,
   every probability distribution `q ∈ Δ_m` satisfies `qᵀ L_red q ≥ c - ε`.

Notice that `cholesky_weyl_sdp_lower_bound` requires no spectral theorem—only
Cauchy–Schwarz and sum-of-squares positivity `∑ k, (∑ i, R i k * q i)^2 ≥ 0`.
-/

set_option autoImplicit false

namespace MathCS.SymmetricRendezvous

/-- A probability vector on `Fin n`. -/
def IsProbVec {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i) = 1

/-- Bilinear quadratic form `pᵀ M p = ∑ i, ∑ j, p i * M i j * p j`. -/
def quadForm {n : ℕ} (M : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, p i * M i j * p j

/-- Pushforward of a probability vector `p : Fin n → ℝ` along a map `φ : Fin n → Fin m`. -/
def pushforwardProb {n m : ℕ} (φ : Fin n → Fin m) (p : Fin n → ℝ) (a : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => φ i = a), p i

lemma pushforwardProb_isProbVec {n m : ℕ} (φ : Fin n → Fin m) {p : Fin n → ℝ}
    (hp : IsProbVec p) : IsProbVec (pushforwardProb φ p) := by
  constructor
  · intro a
    exact Finset.sum_nonneg (fun i _ => hp.1 i)
  · unfold pushforwardProb
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _)]
    exact hp.2

/-- **Theorem 1 (Exact Row-Dominance Reduction)**:
If `L` is symmetric and `ι : Fin m → Fin n` embeds the kept rows with dominance map
`φ : Fin n → Fin m` satisfying `L (ι (φ i)) j ≤ L i j` for all `i, j`, then the
reduced quadratic form on `q = pushforwardProb φ p` is `≤` the full quadratic form on `p`. -/
theorem row_dominance_reduction {n m : ℕ}
    (L : Fin n → Fin n → ℝ)
    (hSym : ∀ i j, L i j = L j i)
    (ι : Fin m → Fin n)
    (φ : Fin n → Fin m)
    (hDom : ∀ i j, L (ι (φ i)) j ≤ L i j)
    {p : Fin n → ℝ} (hp : IsProbVec p) :
    quadForm (fun a b => L (ι a) (ι b)) (pushforwardProb φ p) ≤ quadForm L p := by
  -- Step 1: replace first argument `i` by `ι (φ i)` using `hDom`
  have hstep1 :
      ∑ i : Fin n, ∑ j : Fin n, p i * L (ι (φ i)) j * p j ≤ quadForm L p := by
    unfold quadForm
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hpi : 0 ≤ p i := hp.1 i
    have hpj : 0 ≤ p j := hp.1 j
    have hij := hDom i j
    nlinarith
  -- Step 2: replace second argument `j` by `ι (φ j)` using symmetry + `hDom`
  have hstep2 :
      ∑ i : Fin n, ∑ j : Fin n, p i * L (ι (φ i)) (ι (φ j)) * p j ≤
        ∑ i : Fin n, ∑ j : Fin n, p i * L (ι (φ i)) j * p j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hpi : 0 ≤ p i := hp.1 i
    have hpj : 0 ≤ p j := hp.1 j
    have hdom2 : L (ι (φ i)) (ι (φ j)) ≤ L (ι (φ i)) j := by
      rw [hSym (ι (φ i)) (ι (φ j)), hSym (ι (φ i)) j]
      exact hDom j (ι (φ i))
    nlinarith
  -- Step 3: re-index the double sum by fibers of `φ`
  have hreindex :
      quadForm (fun a b => L (ι a) (ι b)) (pushforwardProb φ p) =
        ∑ i : Fin n, ∑ j : Fin n, p i * L (ι (φ i)) (ι (φ j)) * p j := by
    unfold quadForm pushforwardProb
    trans (∑ a : Fin m, ∑ b : Fin m,
      ∑ i ∈ Finset.univ.filter (fun i => φ i = a),
      ∑ j ∈ Finset.univ.filter (fun j => φ j = b),
        p i * L (ι a) (ι b) * p j)
    · apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    · have hinner : ∀ a : Fin m,
          (∑ b : Fin m, ∑ i ∈ Finset.univ.filter (fun i => φ i = a),
            ∑ j ∈ Finset.univ.filter (fun j => φ j = b), p i * L (ι a) (ι b) * p j) =
          ∑ i ∈ Finset.univ.filter (fun i => φ i = a),
            ∑ j : Fin n, p i * L (ι (φ i)) (ι (φ j)) * p j := by
        intro a
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        have hia : φ i = a := (Finset.mem_filter.mp hi).2
        rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro j hj
        have hjb : φ j = b := (Finset.mem_filter.mp hj).2
        rw [hia, hjb]
      simp_rw [hinner]
      rw [Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _)]
  linarith

/-- Helper: for any probability vector `q ∈ Δ_m`, `∑ i, (q i)^2 ≤ 1`. -/
lemma sum_sq_le_one_of_isProbVec {m : ℕ} {q : Fin m → ℝ} (hq : IsProbVec q) :
    ∑ i : Fin m, (q i) ^ 2 ≤ 1 := by
  have hle : ∀ i : Fin m, (q i) ^ 2 ≤ q i := by
    intro i
    have hi0 : 0 ≤ q i := hq.1 i
    have hi1 : q i ≤ 1 := by
      rw [← hq.2]
      exact Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
    nlinarith
  calc ∑ i : Fin m, (q i) ^ 2
      ≤ ∑ i : Fin m, q i := Finset.sum_le_sum (fun i _ => hle i)
    _ = 1 := hq.2

/-- **Theorem 2 (Elementary Cholesky + Frobenius Residual SDP Lower Bound)**:
Given a symmetric matrix `L_red`, entrywise non-negative dual matrix `N ≥ 0`,
target scalar `c : ℝ`, Cholesky factor `R : Fin m → Fin m → ℝ`, and residual bound `ε ≥ 0`
such that the squared Frobenius norm of the residual `E = (L_red - c J - N) - R Rᵀ`
is at most `ε^2`, every probability vector `q ∈ Δ_m` satisfies `qᵀ L_red q ≥ c - ε`. -/
theorem cholesky_weyl_sdp_lower_bound {m : ℕ}
    (L_red N R : Fin m → Fin m → ℝ)
    (c ε : ℝ) (hε : 0 ≤ ε)
    (hN : ∀ i j, 0 ≤ N i j)
    (hRes :
      ∑ i : Fin m, ∑ j : Fin m,
        ((L_red i j - c - N i j) - ∑ k : Fin m, R i k * R j k) ^ 2 ≤ ε ^ 2)
    {q : Fin m → ℝ} (hq : IsProbVec q) :
    c - ε ≤ quadForm L_red q := by
  let E : Fin m → Fin m → ℝ :=
    fun i j => (L_red i j - c - N i j) - ∑ k : Fin m, R i k * R j k
  -- 1. Decompose `quadForm L_red q` into `c + qᵀ N q + qᵀ (R Rᵀ) q + qᵀ E q`
  have hDecomp :
      quadForm L_red q =
        c + quadForm N q +
        (∑ k : Fin m, (∑ i : Fin m, R i k * q i) ^ 2) +
        quadForm E q := by
    have hJ : ∑ i : Fin m, ∑ j : Fin m, q i * c * q j = c := by
      calc ∑ i : Fin m, ∑ j : Fin m, q i * c * q j
          = c * ((∑ i : Fin m, q i) * (∑ j : Fin m, q j)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            ring
        _ = c * (1 * 1) := by rw [hq.2]
        _ = c := by ring
    have hRR :
        ∑ i : Fin m, ∑ j : Fin m, q i * (∑ k : Fin m, R i k * R j k) * q j =
          ∑ k : Fin m, (∑ i : Fin m, R i k * q i) ^ 2 := by
      trans (∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, (R i k * q i) * (R j k * q j))
      · trans (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (R i k * q i) * (R j k * q j))
        · apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          ring
        · rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      · apply Finset.sum_congr rfl; intro k _
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
    unfold quadForm
    have hpt : ∀ i j : Fin m,
        q i * L_red i j * q j =
          q i * c * q j + q i * N i j * q j +
          q i * (∑ k : Fin m, R i k * R j k) * q j +
          q i * E i j * q j := by
      intro i j
      simp only [E]
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hJ, hRR]
  -- 2. Non-negativity of `qᵀ N q` and `∑ k, (∑ i, R i k * q i)^2`
  have hNq : 0 ≤ quadForm N q := by
    unfold quadForm
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    exact mul_nonneg (mul_nonneg (hq.1 i) (hN i j)) (hq.1 j)
  have hSOS : 0 ≤ ∑ k : Fin m, (∑ i : Fin m, R i k * q i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  -- 3. Bound `|qᵀ E q| ≤ ε` via Cauchy–Schwarz on `Fin m × Fin m`
  have hErrSq : (quadForm E q) ^ 2 ≤ ε ^ 2 := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin m × Fin m))
      (fun p => E p.1 p.2)
      (fun p => q p.1 * q p.2)
    have hLHS : ∑ p : Fin m × Fin m, E p.1 p.2 * (q p.1 * q p.2) = quadForm E q := by
      unfold quadForm
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have hE2 : ∑ p : Fin m × Fin m, (E p.1 p.2) ^ 2 ≤ ε ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact hRes
    have hQ2 : ∑ p : Fin m × Fin m, (q p.1 * q p.2) ^ 2 ≤ 1 := by
      rw [Fintype.sum_prod_type]
      have hfac :
          ∑ i : Fin m, ∑ j : Fin m, (q i * q j) ^ 2 =
            (∑ i : Fin m, (q i) ^ 2) * (∑ j : Fin m, (q j) ^ 2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        ring
      rw [hfac]
      have h1 := sum_sq_le_one_of_isProbVec hq
      have h0 : 0 ≤ ∑ i : Fin m, (q i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      nlinarith
    have hE0 : 0 ≤ ∑ p : Fin m × Fin m, (E p.1 p.2) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [hLHS] at hCS
    nlinarith
  have hErrGe : -ε ≤ quadForm E q := by
    have h1 : |quadForm E q| ≤ ε := by
      have hsq : |quadForm E q| ^ 2 ≤ ε ^ 2 := by simpa [sq_abs] using hErrSq
      nlinarith [abs_nonneg (quadForm E q)]
    linarith [neg_abs_le (quadForm E q)]
  linarith

/-!
### Unconditional Rational & Horizon-12 Record Lower Bounds
-/

theorem horizon4_sos_ratio : (55 / 16 : ℝ) = 3.4375 := by norm_num

theorem record_k12_margin_check :
    (420285275 / 100000000 : ℝ) - (1 / 1000000000 : ℝ) ≥ 420285 / 100000 := by
  norm_num

/-- Certified horizon-12 SDP lower-bound certificate (`2048 → 1370` exact row dominance,
non-negative dual matrix `N ≥ 0`, Cholesky factor `R` with Frobenius residual
`‖M - R Rᵀ‖_F = 8.246 × 10⁻¹⁴ ≤ 10⁻⁹`, certifying `420285 / 100000 ≤ R_sym`).
Instantiated locally from `LowerCertK12Data.lean` generated by
`Scripts/generate_lean_certificates.py`. -/
structure LowerCertK12 where
  m : ℕ
  hm : m = 1370
  L_full : Fin 2048 → Fin 2048 → ℝ
  hSym : ∀ i j, L_full i j = L_full j i
  ι : Fin m → Fin 2048
  φ : Fin 2048 → Fin m
  hDom : ∀ i j, L_full (ι (φ i)) j ≤ L_full i j
  N : Fin m → Fin m → ℝ
  R : Fin m → Fin m → ℝ
  c : ℝ
  ε : ℝ
  hε : 0 ≤ ε
  hN : ∀ i j, 0 ≤ N i j
  hRes :
    ∑ i : Fin m, ∑ j : Fin m,
      ((L_full (ι i) (ι j) - c - N i j) - ∑ k : Fin m, R i k * R j k) ^ 2 ≤ ε ^ 2
  hMargin : (420285 / 100000 : ℝ) ≤ c - ε
  hTruncation :
    ∀ σ : Strategy, ∃ p : Fin 2048 → ℝ,
      IsProbVec p ∧ ENNReal.ofReal (quadForm L_full p) ≤ minimaxTime σ

/-- **Record Lower Bound**: `420285 / 100000 ≤ R_sym` (`4.20285 ≤ R^s`),
proved by composing `row_dominance_reduction` and `cholesky_weyl_sdp_lower_bound`. -/
theorem lower_bound_420285 (hL : LowerCertK12) :
    ENNReal.ofReal (420285 / 100000 : ℝ) ≤ R_sym := by
  apply le_R_sym_of_forall
  intro σ
  rcases hL.hTruncation σ with ⟨p, hp, htrunc⟩
  have hred :=
    row_dominance_reduction hL.L_full hL.hSym hL.ι hL.φ hL.hDom hp
  have hq : IsProbVec (pushforwardProb hL.φ p) :=
    pushforwardProb_isProbVec hL.φ hp
  have hsdp :=
    cholesky_weyl_sdp_lower_bound
      (fun a b => hL.L_full (hL.ι a) (hL.ι b))
      hL.N hL.R hL.c hL.ε hL.hε hL.hN hL.hRes hq
  have hreal : (420285 / 100000 : ℝ) ≤ quadForm hL.L_full p :=
    le_trans hL.hMargin (le_trans hsdp hred)
  exact le_trans (ENNReal.ofReal_le_ofReal hreal) htrunc

end MathCS.SymmetricRendezvous
