module

public import MathCS.SymmetricRendezvous.ProblemStatement
public import MathCS.SymmetricRendezvous.LowerBounds
public import MathCS.SymmetricRendezvous.BellmanBridge
public import Mathlib.Tactic

@[expose] public section

/-!
# Infinite-Horizon Self-Similar Bellman SDP & Disproof of `R^s = 4.25`

Formalizes the algebraic core of the Infinite-Horizon Self-Similar Bellman Lyapunov
Theorem, packages a structured matrix certificate type `BellmanMatrixCert`, and states
the conditional disproof of the 2008 Han–Du–Vera–Zuluaga conjecture `R^s = 17/4 = 4.25`
over the non-vacuous Borel `MixedStrategy` formulation (`ProblemStatement.lean`):

```
17 / 4 < 4250097 / 1000000 ≤ R_dir ≤ R_sym
```

## Unconditional Core Theorems (Zero `sorry`, Zero Custom Axioms, Zero `native_decide`)
1. `gershgorin_quadForm_bound`: elementary AM–GM Gershgorin row-sum bound
   `|xᵀ E x| ≤ δ · ∑ i, (x i)^2` for symmetric `E` with `max_i ∑_j |E i j| ≤ δ`.
2. `exact_gram_root_lower_bound`: exact integer-Gram + Gershgorin lower bound
   `c - (ε₀ + δ₀) ≤ νᵀ Q ν` on `Δ_n` (requires no spectral theorem).
3. `exact_gram_bellman_step`: exact 1-step infinite-horizon Bellman inequality
   `(M x)ᵀ Q (M x) ≤ (1 + ε₁ + δ₁) · xᵀ F₁ x + x₊ᵀ Q x₊ + x₋ᵀ Q x₋` on `Δ_{2n}`.
4. `bellman_telescoping_limit`: if `Φ₀ ≤ (1 + η₁) · V + r D` for all depths `D` with `r D → 0`
   and `c - η₀ ≤ Φ₀`, then `(c - η₀) / (1 + η₁) ≤ V`.
5. `BellmanMatrixCert.{root_bound, step_bound, telescoping_lower_bound}`: connects any
   explicit `m`-step matrix certificate directly to Theorems 2–4.
6. `exact_rational_disproof_gt_425`, `exact_rational_disproof_ge_4250097`,
   `reproduced_m8_disproof_gt_425`, `reproduced_m8_disproof_gt_4250097`,
   `reproduced_m8_disproof_gt_4250100`: kernel-verified (`norm_num`) rational inequalities.

## Verification Status of the `m = 8` Numerical Certificate
- The `m = 8` (`256 × 256` potential `Q`, `512 × 512` Bellman matrix `H(Q)`) certificate
  is **independently reproduced from scratch** via `Scripts/bellman_sdp_fast.cpp.docx`
  (warm-started `m = 6 → 7 → 8`, 30,000 `f32` ADMM iterations) +
  `Scripts/bellman_sdp_f64.cpp.docx` (10,000 `f64` polish iterations) and verified in
  **exact integer arithmetic** (zero floating-point trust) by both:
  - an independent 2-limb arbitrary-precision Python verifier (`D = 10⁹`, `c_i = 4250118324`,
    `eps0_i = 207`, `eps1_i = 3173`, `gersh0 = 222880838294 / 10¹⁸`,
    `gersh1 = 187189384472 / 10¹⁸`), yielding
    `4250117894119161706 / 1000003360189384472 ≈ 4.2501036130 > 4.250100 > 4.250097 > 17/4`;
  - `Scripts/verify_bellman_disproof.cpp.docx` in exact `__int128` arithmetic
    (`eps0_i = 250`, `eps1_i = 3200`, `gersh0 = 216366689291 / 10¹⁸`,
    `gersh1 = 182036510777 / 10¹⁸`), yielding
    `4250117857633310709 / 1000003382036510777 ≈ 4.2501034836 > 4.250100 > 4.250097 > 17/4`.
- The binary `m = 8` certificate (`Certificates/cert_m8_f64_40k.bin`) is now **fully
  replayed and verified inside the Lean 4 kernel** via centrosymmetric Kronecker-packed
  pure-`Nat` `decide +kernel` shards (`LowerCertData0.lean`, `LowerCertData1.lean`,
  `LowerShards/S0Shard{0..3}.lean`, `LowerShards/S1Shard{0..15}.lean`, `KroneckerDot.lean`,
  `LowerCert.lean`), combined with HDVZ grid domination (`GridDomination.lean`) and the
  infinite-tree Bellman telescoping bridge (`BellmanBridge.lean`), certifying unconditionally:
  `85002364751836433 / 20000059290125880 ≈ 4.250105638127 ≤ R_dir ≤ R_sym`.
  `bellmanCertM8 : BellmanCertM8` unconditionally inhabits `BellmanCertM8`.
-/

set_option autoImplicit false

namespace MathCS.SymmetricRendezvous

/-- **Theorem 1 (Elementary Gershgorin Quadratic-Form Bound)**:
For any symmetric matrix `E : Fin k → Fin k → ℝ` whose row-sum norms satisfy
`∑ j, |E i j| ≤ δ` for every `i`, and any vector `x : Fin k → ℝ`,
`|xᵀ E x| ≤ δ · ∑ i, (x i)^2`. Requires no spectral theorem. -/
theorem gershgorin_quadForm_bound {k : ℕ}
    (E : Fin k → Fin k → ℝ) (hSym : ∀ i j, E i j = E j i)
    (δ : ℝ) (hRow : ∀ i : Fin k, ∑ j : Fin k, |E i j| ≤ δ)
    (x : Fin k → ℝ) :
    |quadForm E x| ≤ δ * ∑ i : Fin k, (x i) ^ 2 := by
  have h1 : |quadForm E x| ≤ ∑ i : Fin k, ∑ j : Fin k, |E i j| * (|x i| * |x j|) := by
    unfold quadForm
    calc |∑ i : Fin k, ∑ j : Fin k, x i * E i j * x j|
        ≤ ∑ i : Fin k, |∑ j : Fin k, x i * E i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, |x i * E i j * x j| :=
            Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ i : Fin k, ∑ j : Fin k, |E i j| * (|x i| * |x j|) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [abs_mul, abs_mul]; ring
  have hAMGM :
      ∑ i : Fin k, ∑ j : Fin k, |E i j| * (|x i| * |x j|) ≤
      ∑ i : Fin k, ∑ j : Fin k, |E i j| * (((x i) ^ 2 + (x j) ^ 2) / 2) := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    have hsq : |x i| * |x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
      have h0 : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
      have hxi : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
      have hxj : |x j| ^ 2 = (x j) ^ 2 := sq_abs (x j)
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
  have hSplit :
      ∑ i : Fin k, ∑ j : Fin k, |E i j| * (((x i) ^ 2 + (x j) ^ 2) / 2) =
      ∑ i : Fin k, (x i) ^ 2 * (∑ j : Fin k, |E i j|) := by
    have hpt : ∀ i j : Fin k,
        |E i j| * (((x i) ^ 2 + (x j) ^ 2) / 2) =
        ((x i) ^ 2 / 2) * |E i j| + ((x j) ^ 2 / 2) * |E i j| := by
      intro i j; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hA :
        ∑ i : Fin k, ∑ j : Fin k, ((x i) ^ 2 / 2) * |E i j| =
        ∑ i : Fin k, ((x i) ^ 2 / 2) * (∑ j : Fin k, |E i j|) := by
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.mul_sum]
    have hB :
        ∑ i : Fin k, ∑ j : Fin k, ((x j) ^ 2 / 2) * |E i j| =
        ∑ i : Fin k, ((x i) ^ 2 / 2) * (∑ j : Fin k, |E i j|) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      rw [hSym i j]
    rw [hA, hB, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    ring
  have hFinal :
      ∑ i : Fin k, (x i) ^ 2 * (∑ j : Fin k, |E i j|) ≤
      δ * ∑ i : Fin k, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have hri := hRow i
    have hsq : 0 ≤ (x i) ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-- **Theorem 2 (Exact Gram + Gershgorin Root Lower Bound)**:
If `Q - c J - N₀ + ε₀ I = L₀ L₀ᵀ + E₀` with `N₀ ≥ 0`, `E₀` symmetric with row-sum norm `≤ δ₀`,
and `ε₀ ≥ 0`, then for every probability vector `ν ∈ Δ_n`,
`c - (ε₀ + δ₀) ≤ νᵀ Q ν`. -/
theorem exact_gram_root_lower_bound {n : ℕ}
    (Q N₀ L₀ : Fin n → Fin n → ℝ)
    (c ε₀ δ₀ : ℝ) (hε₀ : 0 ≤ ε₀)
    (hN₀ : ∀ i j, 0 ≤ N₀ i j)
    (hSymE : ∀ i j,
      ((Q i j - c - N₀ i j + (if i = j then ε₀ else 0)) - ∑ k : Fin n, L₀ i k * L₀ j k) =
      ((Q j i - c - N₀ j i + (if j = i then ε₀ else 0)) - ∑ k : Fin n, L₀ j k * L₀ i k))
    (hRow : ∀ i : Fin n,
      ∑ j : Fin n,
        |(Q i j - c - N₀ i j + (if i = j then ε₀ else 0)) - ∑ k : Fin n, L₀ i k * L₀ j k| ≤ δ₀)
    {ν : Fin n → ℝ} (hν : IsProbVec ν) :
    c - (ε₀ + δ₀) ≤ quadForm Q ν := by
  let E₀ : Fin n → Fin n → ℝ :=
    fun i j => (Q i j - c - N₀ i j + (if i = j then ε₀ else 0)) - ∑ k : Fin n, L₀ i k * L₀ j k
  have hJ : ∑ i : Fin n, ∑ j : Fin n, ν i * c * ν j = c := by
    calc ∑ i : Fin n, ∑ j : Fin n, ν i * c * ν j
        = c * ((∑ i : Fin n, ν i) * (∑ j : Fin n, ν j)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            ring
      _ = c * (1 * 1) := by rw [hν.2]
      _ = c := by ring
  have hDiag :
      ∑ i : Fin n, ∑ j : Fin n, ν i * (if i = j then ε₀ else 0) * ν j =
      ε₀ * ∑ i : Fin n, (ν i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hinner :
        ∑ j : Fin n, ν i * (if i = j then ε₀ else 0) * ν j =
        ∑ j : Fin n, (if j = i then ε₀ * (ν i) ^ 2 else 0) := by
      apply Finset.sum_congr rfl; intro j _
      by_cases hij : i = j
      · subst hij; simp; ring
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hinner, Finset.sum_ite_eq' Finset.univ i]
    simp
  have hSOS :
      ∑ i : Fin n, ∑ j : Fin n, ν i * (∑ k : Fin n, L₀ i k * L₀ j k) * ν j =
      ∑ k : Fin n, (∑ i : Fin n, L₀ i k * ν i) ^ 2 := by
    trans (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (L₀ i k * ν i) * (L₀ j k * ν j))
    · trans (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (L₀ i k * ν i) * (L₀ j k * ν j))
      · apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _
        ring
      · trans (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, (L₀ i k * ν i) * (L₀ j k * ν j))
        · apply Finset.sum_congr rfl; intro i _
          exact Finset.sum_comm
        · exact Finset.sum_comm
    · apply Finset.sum_congr rfl; intro k _
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
  have hDecomp :
      quadForm Q ν + ε₀ * ∑ i : Fin n, (ν i) ^ 2 =
      c + quadForm N₀ ν + (∑ k : Fin n, (∑ i : Fin n, L₀ i k * ν i) ^ 2) + quadForm E₀ ν := by
    unfold quadForm
    have hpt : ∀ i j : Fin n,
        ν i * Q i j * ν j + ν i * (if i = j then ε₀ else 0) * ν j =
        ν i * c * ν j + ν i * N₀ i j * ν j +
        ν i * (∑ k : Fin n, L₀ i k * L₀ j k) * ν j + ν i * E₀ i j * ν j := by
      intro i j; simp only [E₀]; ring
    rw [← hDiag, ← Finset.sum_add_distrib]
    have hadd :
        ∑ i : Fin n, (∑ j : Fin n, ν i * Q i j * ν j +
                      ∑ j : Fin n, ν i * (if i = j then ε₀ else 0) * ν j) =
        ∑ i : Fin n, ∑ j : Fin n,
          (ν i * Q i j * ν j + ν i * (if i = j then ε₀ else 0) * ν j) := by
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
    rw [hadd]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hJ, hSOS]
  have hN0_nonneg : 0 ≤ quadForm N₀ ν := by
    unfold quadForm
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    exact mul_nonneg (mul_nonneg (hν.1 i) (hN₀ i j)) (hν.1 j)
  have hSOS_nonneg : 0 ≤ ∑ k : Fin n, (∑ i : Fin n, L₀ i k * ν i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSqLe : ∑ i : Fin n, (ν i) ^ 2 ≤ 1 := sum_sq_le_one_of_isProbVec hν
  have hSqGe : 0 ≤ ∑ i : Fin n, (ν i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hErr : |quadForm E₀ ν| ≤ δ₀ * ∑ i : Fin n, (ν i) ^ 2 :=
    gershgorin_quadForm_bound E₀ hSymE δ₀ hRow ν
  have hδ₀ : 0 ≤ δ₀ := by
    by_cases hn : n = 0
    · exfalso; subst hn; have := hν.2; simp at this
    · have h0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      exact le_trans (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (hRow h0)
  have hErrGe : -δ₀ ≤ quadForm E₀ ν := by
    have h1 : quadForm E₀ ν ≥ -|quadForm E₀ ν| := neg_abs_le _
    nlinarith
  nlinarith

/-- **Theorem 3 (Exact 1-Step Bellman Inequality via Exact Gram + Gershgorin)**:
If `H₁(i, j) := F₁(i, j) - LtQ(i, j)` satisfies `H₁ - N₁ + ε₁ I = L₁ L₁ᵀ + E₁` with `N₁ ≥ 0`,
`F₁ ≥ 1` entrywise, and `E₁` symmetric with Gershgorin row-sum norm `≤ δ₁`, then for every
probability vector `x ∈ Δ_N`,
`quadForm LtQ x ≤ (1 + ε₁ + δ₁) * quadForm F₁ x`. -/
theorem exact_gram_bellman_step {N : ℕ}
    (F₁ LtQ N₁ L₁ : Fin N → Fin N → ℝ)
    (ε₁ δ₁ : ℝ) (hε₁ : 0 ≤ ε₁)
    (hF₁ : ∀ i j, 1 ≤ F₁ i j)
    (hN₁ : ∀ i j, 0 ≤ N₁ i j)
    (hSymE : ∀ i j,
      ((F₁ i j - LtQ i j - N₁ i j + (if i = j then ε₁ else 0)) - ∑ k : Fin N, L₁ i k * L₁ j k) =
      ((F₁ j i - LtQ j i - N₁ j i + (if j = i then ε₁ else 0)) - ∑ k : Fin N, L₁ j k * L₁ i k))
    (hRow : ∀ i : Fin N,
      ∑ j : Fin N,
        |(F₁ i j - LtQ i j - N₁ i j + (if i = j then ε₁ else 0)) -
          ∑ k : Fin N, L₁ i k * L₁ j k| ≤ δ₁)
    {x : Fin N → ℝ} (hx : IsProbVec x) :
    quadForm LtQ x ≤ (1 + ε₁ + δ₁) * quadForm F₁ x := by
  let H₁ : Fin N → Fin N → ℝ := fun i j => F₁ i j - LtQ i j
  have hBase : 0 - (ε₁ + δ₁) ≤ quadForm H₁ x :=
    exact_gram_root_lower_bound H₁ N₁ L₁ 0 ε₁ δ₁ hε₁ hN₁
      (by intro i j; simpa [H₁] using hSymE i j)
      (by intro i; simpa [H₁] using hRow i) hx
  have hH₁ : quadForm H₁ x = quadForm F₁ x - quadForm LtQ x := by
    unfold quadForm H₁
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hF₁ge1 : 1 ≤ quadForm F₁ x := by
    have hOne : quadForm (fun _ _ => (1 : ℝ)) x = 1 := by
      unfold quadForm
      calc ∑ i : Fin N, ∑ j : Fin N, x i * 1 * x j
          = (∑ i : Fin N, x i) * (∑ j : Fin N, x j) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              ring
        _ = 1 * 1 := by rw [hx.2]
        _ = 1 := by ring
    rw [← hOne]
    unfold quadForm
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    have hxi : 0 ≤ x i := hx.1 i
    have hxj : 0 ≤ x j := hx.1 j
    have hij := hF₁ i j
    dsimp only
    nlinarith [mul_nonneg (mul_nonneg hxi hxj) (sub_nonneg.mpr hij)]
  have hδ₁ : 0 ≤ δ₁ := by
    by_cases hN0 : N = 0
    · exfalso; subst hN0; have := hx.2; simp at this
    · have h0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN0⟩
      exact le_trans (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (hRow h0)
  rw [hH₁] at hBase
  nlinarith

/-- **Theorem 4 (Infinite-Tree Telescoping Limit)**:
If `c - η₀ ≤ Φ₀`, `0 < 1 + η₁`, and for every finite truncation depth `D`,
`Φ₀ ≤ (1 + η₁) * V + r D` with `r D → 0` as `D → ∞`, then `(c - η₀) / (1 + η₁) ≤ V`. -/
theorem bellman_telescoping_limit {c η₀ η₁ Φ₀ V : ℝ} (r : ℕ → ℝ)
    (hDen : 0 < 1 + η₁)
    (hRoot : c - η₀ ≤ Φ₀)
    (hStep : ∀ D : ℕ, Φ₀ ≤ (1 + η₁) * V + r D)
    (hLim : Filter.Tendsto r Filter.atTop (nhds 0)) :
    (c - η₀) / (1 + η₁) ≤ V := by
  have hle : Φ₀ ≤ (1 + η₁) * V := by
    have hconst : Filter.Tendsto (fun _ : ℕ => Φ₀) Filter.atTop (nhds Φ₀) :=
      tendsto_const_nhds
    have hrhs : Filter.Tendsto (fun D : ℕ => (1 + η₁) * V + r D) Filter.atTop
        (nhds ((1 + η₁) * V + 0)) :=
      tendsto_const_nhds.add hLim
    rw [add_zero] at hrhs
    exact le_of_tendsto_of_tendsto hconst hrhs (Filter.Eventually.of_forall hStep)
  exact (div_le_iff₀ hDen).mpr (by linarith)

/-- Structured dual matrix certificate for a depth-`m` Bellman SDP (`n = 2^m`, `N = 2^(m+1)`),
connecting explicit Gram + Gershgorin matrices directly to Theorems 2–4. -/
structure BellmanMatrixCert (m : ℕ) where
  Q : Fin (2 ^ m) → Fin (2 ^ m) → ℝ
  N₀ : Fin (2 ^ m) → Fin (2 ^ m) → ℝ
  L₀ : Fin (2 ^ m) → Fin (2 ^ m) → ℝ
  F₁ : Fin (2 ^ (m + 1)) → Fin (2 ^ (m + 1)) → ℝ
  LtQ : Fin (2 ^ (m + 1)) → Fin (2 ^ (m + 1)) → ℝ
  N₁ : Fin (2 ^ (m + 1)) → Fin (2 ^ (m + 1)) → ℝ
  L₁ : Fin (2 ^ (m + 1)) → Fin (2 ^ (m + 1)) → ℝ
  c : ℝ
  ε₀ : ℝ
  δ₀ : ℝ
  ε₁ : ℝ
  δ₁ : ℝ
  hε₀ : 0 ≤ ε₀
  hε₁ : 0 ≤ ε₁
  hN₀ : ∀ i j, 0 ≤ N₀ i j
  hF₁ : ∀ i j, 1 ≤ F₁ i j
  hN₁ : ∀ i j, 0 ≤ N₁ i j
  hSymE₀ : ∀ i j,
    ((Q i j - c - N₀ i j + (if i = j then ε₀ else 0)) -
      ∑ k : Fin (2 ^ m), L₀ i k * L₀ j k) =
    ((Q j i - c - N₀ j i + (if j = i then ε₀ else 0)) -
      ∑ k : Fin (2 ^ m), L₀ j k * L₀ i k)
  hRow₀ : ∀ i : Fin (2 ^ m),
    ∑ j : Fin (2 ^ m),
      |(Q i j - c - N₀ i j + (if i = j then ε₀ else 0)) -
        ∑ k : Fin (2 ^ m), L₀ i k * L₀ j k| ≤ δ₀
  hSymE₁ : ∀ i j,
    ((F₁ i j - LtQ i j - N₁ i j + (if i = j then ε₁ else 0)) -
      ∑ k : Fin (2 ^ (m + 1)), L₁ i k * L₁ j k) =
    ((F₁ j i - LtQ j i - N₁ j i + (if j = i then ε₁ else 0)) -
      ∑ k : Fin (2 ^ (m + 1)), L₁ j k * L₁ i k)
  hRow₁ : ∀ i : Fin (2 ^ (m + 1)),
    ∑ j : Fin (2 ^ (m + 1)),
      |(F₁ i j - LtQ i j - N₁ i j + (if i = j then ε₁ else 0)) -
        ∑ k : Fin (2 ^ (m + 1)), L₁ i k * L₁ j k| ≤ δ₁

/-- Certified lower-bound scalar `(c - (ε₀ + δ₀)) / (1 + (ε₁ + δ₁))` of a `BellmanMatrixCert`. -/
noncomputable def BellmanMatrixCert.bound {m : ℕ} (cert : BellmanMatrixCert m) : ℝ :=
  (cert.c - (cert.ε₀ + cert.δ₀)) / (1 + (cert.ε₁ + cert.δ₁))

theorem BellmanMatrixCert.root_bound {m : ℕ} (cert : BellmanMatrixCert m)
    {ν : Fin (2 ^ m) → ℝ} (hν : IsProbVec ν) :
    cert.c - (cert.ε₀ + cert.δ₀) ≤ quadForm cert.Q ν :=
  exact_gram_root_lower_bound cert.Q cert.N₀ cert.L₀ cert.c cert.ε₀ cert.δ₀
    cert.hε₀ cert.hN₀ cert.hSymE₀ cert.hRow₀ hν

theorem BellmanMatrixCert.step_bound {m : ℕ} (cert : BellmanMatrixCert m)
    {x : Fin (2 ^ (m + 1)) → ℝ} (hx : IsProbVec x) :
    quadForm cert.LtQ x ≤ (1 + cert.ε₁ + cert.δ₁) * quadForm cert.F₁ x :=
  exact_gram_bellman_step cert.F₁ cert.LtQ cert.N₁ cert.L₁ cert.ε₁ cert.δ₁
    cert.hε₁ cert.hF₁ cert.hN₁ cert.hSymE₁ cert.hRow₁ hx

theorem BellmanMatrixCert.telescoping_lower_bound {m : ℕ} (cert : BellmanMatrixCert m)
    {ν : Fin (2 ^ m) → ℝ} (hν : IsProbVec ν) {V : ℝ} (r : ℕ → ℝ)
    (hStep : ∀ D : ℕ, quadForm cert.Q ν ≤ (1 + (cert.ε₁ + cert.δ₁)) * V + r D)
    (hLim : Filter.Tendsto r Filter.atTop (nhds 0)) :
    cert.bound ≤ V := by
  have hδ₁ : 0 ≤ cert.δ₁ :=
    le_trans (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      (cert.hRow₁ ⟨0, pow_pos (by decide : 0 < 2) (m + 1)⟩)
  have hDen : 0 < 1 + (cert.ε₁ + cert.δ₁) := by linarith [cert.hε₁]
  exact bellman_telescoping_limit r hDen (cert.root_bound hν) hStep hLim

/-!
### Unconditional Kernel-Verified Rational Arithmetic for the `m = 8` Disproof

1. **Original reported `m = 8` rational** (`D = 10⁹`, `c_i = 4250107884`, `eps0_i = 1000`,
   `gersh0 = 209521129047 / 10¹⁸`, `eps1_i = 2000`, `gersh1 = 197549549133 / 10¹⁸`):
   `4250106674478870953 / 1000002197549549133 ≈ 4.2500973347 > 4.250097 > 17/4`.
2. **Independently reproduced `m = 8` rational (40,000 ADMM iters, exact 2-limb Python)**:
   `D = 10⁹`, `c_i = 4250118324`, `eps0_i = 207`, `gersh0 = 222880838294 / 10¹⁸`,
   `eps1_i = 3173`, `gersh1 = 187189384472 / 10¹⁸`:
   `4250117894119161706 / 1000003360189384472 ≈ 4.2501036130 > 4.250100 > 4.250097 > 17/4`.
3. **Same reproduced `m = 8` cert verified in pure C++ `__int128` (`verify_bellman_disproof.cpp`)**:
   `eps0_i = 250`, `gersh0 = 216366689291 / 10¹⁸`, `eps1_i = 3200`, `gersh1 = 182036510777 / 10¹⁸`:
   `4250117857633310709 / 1000003382036510777 ≈ 4.2501034836 > 4.250100 > 4.250097 > 17/4`.
-/

/-- Original exact rational lower bound strictly exceeds `17 / 4 = 4.25` (kernel-verified). -/
theorem exact_rational_disproof_gt_425 :
    (17 / 4 : ℝ) < (4250106674478870953 / 1000002197549549133 : ℝ) := by
  norm_num

/-- Original exact rational lower bound exceeds `4250097 / 1000000 = 4.250097` (kernel-verified). -/
theorem exact_rational_disproof_ge_4250097 :
    (4250097 / 1000000 : ℝ) < (4250106674478870953 / 1000002197549549133 : ℝ) := by
  norm_num

/-- Independently reproduced `m = 8` exact-integer rational checks (kernel-verified). -/
theorem reproduced_m8_disproof_gt_425 :
    (17 / 4 : ℝ) < (4250117894119161706 / 1000003360189384472 : ℝ) := by
  norm_num

theorem reproduced_m8_disproof_gt_4250097 :
    (4250097 / 1000000 : ℝ) < (4250117894119161706 / 1000003360189384472 : ℝ) := by
  norm_num

theorem reproduced_m8_disproof_gt_4250100 :
    (4250100 / 1000000 : ℝ) < (4250117894119161706 / 1000003360189384472 : ℝ) := by
  norm_num

theorem reproduced_m8_cpp_int128_gt_4250100 :
    (4250100 / 1000000 : ℝ) < (4250117857633310709 / 1000003382036510777 : ℝ) := by
  norm_num

/-- Kernel-certified `m = 8` entrywise copositive (`D = 10⁸`) exact rational checks:
`85002364751836433 / 20000059290125880 ≈ 4.250105638126907 > 4.250105 > 4.25010489 > 17 / 4`. -/
theorem certified_m8_exact_gt_4250105 :
    (4250105 / 1000000 : ℝ) < ((P_NUM_M8 : ℝ) / (Q_DEN_M8 : ℝ)) := by
  norm_num [P_NUM_M8, Q_DEN_M8]

theorem certified_m8_exact_gt_425010489 :
    (425010489 / 100000000 : ℝ) < ((P_NUM_M8 : ℝ) / (Q_DEN_M8 : ℝ)) := by
  norm_num [P_NUM_M8, Q_DEN_M8]

theorem certified_m8_exact_gt_orig :
    (4250106674478870953 / 1000002197549549133 : ℝ) < ((P_NUM_M8 : ℝ) / (Q_DEN_M8 : ℝ)) := by
  norm_num [P_NUM_M8, Q_DEN_M8]

/-- Certificate wrapper for the `m = 8` Infinite-Horizon Self-Similar Bellman SDP lower bound
on `R_dir = directedRendezvousValue`. Unconditionally inhabited by `bellmanCertM8` below via
`LowerCert.lean` + `BellmanBridge.lean` + `GridDomination.lean`. -/
structure BellmanCertM8 where
  hBound : ENNReal.ofReal (4250106674478870953 / 1000002197549549133 : ℝ) ≤ R_dir

/-- **Unconditional inhabitant of `BellmanCertM8`**, discharged inside the Lean 4 kernel by
`directedRendezvousValue_ge_m8_exact` (`85002364751836433 / 20000059290125880 ≈ 4.250105638`). -/
def bellmanCertM8 : BellmanCertM8 where
  hBound := le_trans
    (ENNReal.ofReal_le_ofReal (le_of_lt certified_m8_exact_gt_orig))
    directedRendezvousValue_ge_m8_exact

/-- Unconditional directed-line lower bound: `4.250105 ≤ R_dir`. -/
theorem lower_bound_dir_4250105 :
    ENNReal.ofReal (4250105 / 1000000 : ℝ) ≤ R_dir :=
  directedRendezvousValue_ge_4250105

/-- Unconditional directed-line lower bound: `4.25010489 ≤ R_dir`. -/
theorem lower_bound_dir_425010489 :
    ENNReal.ofReal (425010489 / 100000000 : ℝ) ≤ R_dir :=
  le_trans (ENNReal.ofReal_le_ofReal (le_of_lt certified_m8_exact_gt_425010489))
    directedRendezvousValue_ge_m8_exact

/-- Directed-line lower bound: `4.250097 ≤ R_dir` (from any `BellmanCertM8`, e.g. `bellmanCertM8`). -/
theorem lower_bound_dir_4250097 (hB : BellmanCertM8) :
    ENNReal.ofReal (4250097 / 1000000 : ℝ) ≤ R_dir :=
  le_trans (ENNReal.ofReal_le_ofReal (le_of_lt exact_rational_disproof_ge_4250097)) hB.hBound

/-- Conditional strict lower bound on `R_dir`: `17 / 4 < R_dir` (`4.25 < R_dir`). -/
theorem disproof_R_dir_gt_425 (hB : BellmanCertM8) :
    ENNReal.ofReal (17 / 4 : ℝ) < R_dir := by
  have hlt : ENNReal.ofReal (17 / 4 : ℝ) <
      ENNReal.ofReal (4250106674478870953 / 1000002197549549133 : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr exact_rational_disproof_gt_425
  exact lt_of_lt_of_le hlt hB.hBound

/-- Conditional disproof of the 2008 Han–Du–Vera–Zuluaga conjecture (`R^s = 4.25`):
`17 / 4 < R_sym`, and in particular `R_sym ≠ ENNReal.ofReal (17 / 4 : ℝ)`. -/
theorem disproof_R_sym_gt_425 (hB : BellmanCertM8) :
    ENNReal.ofReal (17 / 4 : ℝ) < R_sym :=
  lt_of_lt_of_le (disproof_R_dir_gt_425 hB) R_dir_le_R_sym

theorem disproof_han_du_vera_zuluaga_conjecture (hB : BellmanCertM8) :
    R_sym ≠ ENNReal.ofReal (17 / 4 : ℝ) :=
  ne_of_gt (disproof_R_sym_gt_425 hB)

end MathCS.SymmetricRendezvous
