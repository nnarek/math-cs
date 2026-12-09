module

public import MathCS.SymmetricRendezvous.ProblemStatement
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
# Lower Bounds for Alpern's Symmetric Rendezvous Problem

Proves unconditionally (zero `sorry`, zero custom axioms, zero `native_decide`) the four
core algebraic theorems underlying finite-horizon SDP lower bounds:
1. `row_dominance_reduction`: exact entrywise row-dominance elimination on the simplex.
2. `cholesky_weyl_sdp_lower_bound`: elementary Cauchy–Schwarz + Cholesky Frobenius
   residual bound `qᵀ L_red q ≥ c - ε` (requires no spectral theorem).
3. `block_circulant_quadForm_decomp`: orthogonal sum/difference identity
   `[x; y]ᵀ [[U, V], [V, U]] [x; y] = 1/2 (x+y)ᵀ (U+V)(x+y) + 1/2 (x-y)ᵀ (U-V)(x-y)`.
4. `self_play_fixed_point_lower_bound`: self-consistent fixed-point theorem:
   if `c_diag < c_est` and `R ≥ c_est + (R - c_diag) * s` for `s ∈ [0, 1]`, then `c_est ≤ R`.

Also exposes the external-certificate hypothesis `LowerCertDirK12` for the earlier
horizon-12 (`4096 × 4096`, `4.23310 ≤ R_dir`) solver `Scripts/lower_dir_sdp.cpp`
(superseded by the infinite-horizon `m = 8` Bellman SDP in `BellmanDisproof.lean`).
Note: `cert_dir_k12.bin` is not stored in this repository and is not kernel-replayed in Lean.
-/

set_option autoImplicit false

namespace MathCS.SymmetricRendezvous

/-- A probability vector on `Fin n`. -/
def IsProbVec {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i) = 1

/-- Bilinear quadratic form `pᵀ M p = ∑ i, ∑ j, p i * M i j * p j`. -/
def quadForm {n : ℕ} (M : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, p i * M i j * p j

/-- Pushforward of a probability vector `p : Fin n → ℝ` along `φ : Fin n → Fin m`. -/
def pushforwardProb {n m : ℕ} (φ : Fin n → Fin m) (p : Fin n → ℝ) (a : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => φ i = a), p i

lemma pushforwardProb_isProbVec {n m : ℕ} (φ : Fin n → Fin m) {p : Fin n → ℝ}
    (hp : IsProbVec p) : IsProbVec (pushforwardProb φ p) := by
  constructor
  · intro a
    exact Finset.sum_nonneg (fun i _ => hp.1 i)
  · unfold pushforwardProb
    rw [Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _)]
    exact hp.2

/-- **Theorem 1 (Exact Row-Dominance Reduction)**. -/
theorem row_dominance_reduction {n m : ℕ}
    (L : Fin n → Fin n → ℝ)
    (hSym : ∀ i j, L i j = L j i)
    (ι : Fin m → Fin n)
    (φ : Fin n → Fin m)
    (hDom : ∀ i j, L (ι (φ i)) j ≤ L i j)
    {p : Fin n → ℝ} (hp : IsProbVec p) :
    quadForm (fun a b => L (ι a) (ι b)) (pushforwardProb φ p) ≤ quadForm L p := by
  have hstep1 :
      ∑ i : Fin n, ∑ j : Fin n, p i * L (ι (φ i)) j * p j ≤ quadForm L p := by
    unfold quadForm
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    have hpi : 0 ≤ p i := hp.1 i
    have hpj : 0 ≤ p j := hp.1 j
    have hij := hDom i j
    nlinarith [mul_nonneg hpi hpj]
  have hstep2 :
      ∑ i : Fin n, ∑ j : Fin n, p i * L (ι (φ i)) (ι (φ j)) * p j ≤
        ∑ i : Fin n, ∑ j : Fin n, p i * L (ι (φ i)) j * p j := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    have hpi : 0 ≤ p i := hp.1 i
    have hpj : 0 ≤ p j := hp.1 j
    have hdom2 : L (ι (φ i)) (ι (φ j)) ≤ L (ι (φ i)) j := by
      rw [hSym (ι (φ i)) (ι (φ j)), hSym (ι (φ i)) j]
      exact hDom j (ι (φ i))
    nlinarith [mul_nonneg hpi hpj]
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
      rw [Finset.sum_mul, Finset.sum_mul_sum]
    · have hinner : ∀ a : Fin m,
          (∑ b : Fin m, ∑ i ∈ Finset.univ.filter (fun i => φ i = a),
            ∑ j ∈ Finset.univ.filter (fun j => φ j = b), p i * L (ι a) (ι b) * p j) =
          ∑ i ∈ Finset.univ.filter (fun i => φ i = a),
            ∑ j : Fin n, p i * L (ι (φ i)) (ι (φ j)) * p j := by
        intro a
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i hi
        have hia : φ i = a := (Finset.mem_filter.mp hi).2
        rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro j hj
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

/-- **Theorem 2 (Elementary Cholesky + Frobenius Residual SDP Lower Bound)**. -/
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
        · trans (∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, (R i k * q i) * (R j k * q j))
          · apply Finset.sum_congr rfl; intro i _
            exact Finset.sum_comm
          · exact Finset.sum_comm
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
      intro i j; simp only [E]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hJ, hRR]
  have hNq : 0 ≤ quadForm N q := by
    unfold quadForm
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    exact mul_nonneg (mul_nonneg (hq.1 i) (hN i j)) (hq.1 j)
  have hSOS : 0 ≤ ∑ k : Fin m, (∑ i : Fin m, R i k * q i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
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
      rw [Fintype.sum_prod_type]; exact hRes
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

/-- **Theorem 3 (Block-Circulant Orthogonal Decomposition)**. -/
theorem block_circulant_quadForm_decomp {m : ℕ}
    (U V : Fin m → Fin m → ℝ) (x y : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m,
      (x i * U i j * x j + x i * V i j * y j + y i * V i j * x j + y i * U i j * y j)) =
    (1 / 2 : ℝ) * quadForm (fun i j => U i j + V i j) (fun i => x i + y i) +
    (1 / 2 : ℝ) * quadForm (fun i j => U i j - V i j) (fun i => x i - y i) := by
  unfold quadForm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  ring

/-- **Theorem 4 (Self-Play Fixed-Point Lower Bound)**. -/
theorem self_play_fixed_point_lower_bound {R c_diag c_est s : ℝ}
    (hgap : c_diag < c_est) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hineq : c_est + (R - c_diag) * s ≤ R) :
    c_est ≤ R := by
  have hge : c_diag ≤ R := by
    by_contra hlt
    push_neg at hlt
    have hmul : (R - c_diag) * 1 ≤ (R - c_diag) * s :=
      mul_le_mul_of_nonpos_left hs1 (by linarith)
    linarith
  have hnonneg : 0 ≤ (R - c_diag) * s := mul_nonneg (by linarith) hs0
  linarith

/-!
### External-Certificate Hypothesis (`k = 12`: `423310 / 100000 ≤ R_dir ≤ R_sym`)
-/

theorem record_dir_k12_margin :
    (423310514 / 100000000 : ℝ) - (1 / 10000000 : ℝ) ≥ 423310 / 100000 := by
  norm_num

/-- External-certificate hypothesis for the horizon-12 block-circulant directed-line SDP
(`Scripts/lower_dir_sdp.cpp`, full `4096 × 4096` matrix). Superseded by `BellmanCertM8`.
With `R_dir = directedRendezvousValue` over general Borel `MixedStrategy`, this is a
genuine (non-vacuous) hypothesis; note `cert_dir_k12.bin` is not bundled in the repository
and is not kernel-replayed inside Lean. -/
structure LowerCertDirK12 where
  hBound : ENNReal.ofReal (423310 / 100000 : ℝ) ≤ R_dir

/-- Conditional directed-line lower bound: `423310 / 100000 ≤ R_dir`. -/
theorem lower_bound_dir_423310 (hD : LowerCertDirK12) :
    ENNReal.ofReal (423310 / 100000 : ℝ) ≤ R_dir :=
  hD.hBound

/-- Conditional undirected lower bound via `R_dir ≤ R_sym`: `423310 / 100000 ≤ R_sym`. -/
theorem lower_bound_sym_423310 (hD : LowerCertDirK12) :
    ENNReal.ofReal (423310 / 100000 : ℝ) ≤ R_sym :=
  le_trans (lower_bound_dir_423310 hD) R_dir_le_R_sym

end MathCS.SymmetricRendezvous
