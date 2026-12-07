module

public import MathCS.SymmetricRendezvous.KroneckerDot
public import MathCS.SymmetricRendezvous.LowerShards.S0Shard0
public import MathCS.SymmetricRendezvous.LowerShards.S0Shard1
public import MathCS.SymmetricRendezvous.LowerShards.S0Shard2
public import MathCS.SymmetricRendezvous.LowerShards.S0Shard3
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard0
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard1
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard2
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard3
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard4
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard5
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard6
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard7
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard8
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard9
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard10
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard11
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard12
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard13
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard14
public import MathCS.SymmetricRendezvous.LowerShards.S1Shard15

/-!
# Assembled `m = 8` Bellman SDP Lower-Bound Certificate (`4.250105638... > 17 / 4`)

Combines all 4 `S₀` shards (8,256 upper-triangular pairs, `128 × 128` blocks) and all 16 `S₁`
shards (32,896 upper-triangular pairs, `256 × 256` blocks) — all verified inside the Lean 4
kernel by `decide +kernel` without `native_decide` or stored slack matrices `N₀, N₁` — to prove:

* `lowerCertM8_root_quadForm`:
  `P_NUM_M8 * (∑ u, z u)² ≤ 2 * D_SCALE * ∑ u, ∑ v, qIntM8 u v * z u * z v`
* `lowerCertM8_step_quadForm`:
  `2 * D_SCALE * ∑ a, ∑ b, ltQInt 8 qIntM8 a b * z a * z b ≤ Q_DEN_M8 * ∑ a, ∑ b, f1Real 8 a b * z a * z b`

for every nonnegative vector `z`, with
`P_NUM_M8 = 85002364751836433` and `Q_DEN_M8 = 20000059290125880`
(`P_NUM_M8 / Q_DEN_M8 ≈ 4.250105638127 > 4.250105 > 4.25010489 > 17 / 4`).

Shard-assembly pattern adapted from `PALOMAR-2026-12-05-000052`
(`truth-mines/alpern-symmetric-rendezvous@2910f0374225`, `AlpernRendezvous/LowerCert.lean`,
MIT License, Copyright (c) 2026 Toru Tanaka).
-/

set_option autoImplicit false

@[expose] public section

namespace MathCS.SymmetricRendezvous

/-- Bellman difference operator `Lᵀ Q` on length-`(m + 1)` binary codes:
`Lᵀ Q [a, b] = Q[a/2, b/2] - Q[a, b]` if `a, b < 2^m`,
`Q[a/2, b/2] - Q[a - 2^m, b - 2^m]` if `a, b ≥ 2^m`, else `Q[a/2, b/2]`. -/
def ltQInt (m : ℕ) (Q : Fin (2 ^ m) → Fin (2 ^ m) → ℤ)
    (a b : Fin (2 ^ (m + 1))) : ℤ :=
  let n := 2 ^ m
  have ha2 : a.1 < 2 * n := lt_of_lt_of_eq a.2 (by dsimp only [n]; rw [pow_succ, mul_comm])
  have hb2 : b.1 < 2 * n := lt_of_lt_of_eq b.2 (by dsimp only [n]; rw [pow_succ, mul_comm])
  have ha : a.1 / 2 < n := by omega
  have hb : b.1 / 2 < n := by omega
  let base := Q ⟨a.1 / 2, ha⟩ ⟨b.1 / 2, hb⟩
  if h1 : a.1 < n ∧ b.1 < n then base - Q ⟨a.1, h1.1⟩ ⟨b.1, h1.2⟩
  else if h2 : n ≤ a.1 ∧ n ≤ b.1 then
    base - Q ⟨a.1 - n, by omega⟩ ⟨b.1 - n, by omega⟩
  else base

/-- Exact closing-time cost matrix `F₁[a, b]`: `1` on same-first-step blocks, and
`1 + cmatSpec m u v / 2` on cross blocks `(u, 2^m + v)` and `(2^m + v, u)`. -/
noncomputable def f1Real (m : ℕ) (a b : Fin (2 ^ (m + 1))) : ℝ :=
  let n := 2 ^ m
  if a.1 < n ∧ n ≤ b.1 then 1 + (cmatSpec m a.1 (b.1 - n) : ℝ) / 2
  else if n ≤ a.1 ∧ b.1 < n then 1 + (cmatSpec m b.1 (a.1 - n) : ℝ) / 2
  else 1

/-- Integer target matrix `T₀[u, v] = 2 * D * Q[u, v] - P_NUM_M8` (`256 × 256`). -/
def targetMat0 (u v : Fin (2 * H0_DIM)) : ℤ :=
  2 * (D_SCALE : ℤ) * qIntM8 u v - (P_NUM_M8 : ℤ)

/-- Integer target matrix `T₁[a, b] = Q_DEN_M8 + D² * c_ext[a, b] - 2 * D * (Lᵀ Q)[a, b]`
(`512 × 512`). -/
def targetMat1 (a b : Fin (2 * H1_DIM)) : ℤ :=
  let cExt : ℕ :=
    if a.1 < 256 ∧ 256 ≤ b.1 then cmatSpec 8 a.1 (b.1 - 256)
    else if 256 ≤ a.1 ∧ b.1 < 256 then cmatSpec 8 b.1 (a.1 - 256)
    else 0
  (Q_DEN_M8 : ℤ) + (D_SQ : ℤ) * (cExt : ℤ) -
    2 * (D_SCALE : ℤ) * ltQInt 8 qIntM8 a b

private lemma s0_pair_le {i j : Fin H0_DIM} (hij : i.1 ≤ j.1) :
    (∑ k : Fin H0_DIM, lowerCertL0p i k * lowerCertL0p j k) +
      (∑ k : Fin H0_DIM, lowerCertL0m i k * lowerCertL0m j k) ≤
        targetMat0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ∧
    (∑ k : Fin H0_DIM, lowerCertL0p i k * lowerCertL0p j k) -
      (∑ k : Fin H0_DIM, lowerCertL0m i k * lowerCertL0m j k) ≤
        targetMat0 ⟨i.1, by omega⟩ ⟨255 - j.1, by have := j.2; dsimp [H0_DIM] at *; omega⟩ := by
  by_cases h1 : i.1 < 17
  · exact checkRangeGoS0_allRows_sound 0 17 lowerCert_s0Shard0 (by omega) h1 hij
  · by_cases h2 : i.1 < 37
    · exact checkRangeGoS0_allRows_sound 17 37 lowerCert_s0Shard1 (by omega) h2 hij
    · by_cases h3 : i.1 < 64
      · exact checkRangeGoS0_allRows_sound 37 64 lowerCert_s0Shard2 (by omega) h3 hij
      · exact checkRangeGoS0_allRows_sound 64 128 lowerCert_s0Shard3 (by omega) i.2 hij

private lemma s1_pair_le {i j : Fin H1_DIM} (hij : i.1 ≤ j.1) :
    (∑ k : Fin H1_DIM, lowerCertL1p i k * lowerCertL1p j k) +
      (∑ k : Fin H1_DIM, lowerCertL1m i k * lowerCertL1m j k) ≤
        (Q_DEN_M8 : ℤ) - 2 * (D_SCALE : ℤ) *
          (qIntM8 ⟨i.1 / 2, by have := i.2; dsimp [H1_DIM] at *; omega⟩
            ⟨j.1 / 2, by have := j.2; dsimp [H1_DIM] at *; omega⟩ - qIntM8 i j) ∧
    (∑ k : Fin H1_DIM, lowerCertL1p i k * lowerCertL1p j k) -
      (∑ k : Fin H1_DIM, lowerCertL1m i k * lowerCertL1m j k) ≤
        (Q_DEN_M8 : ℤ) + (D_SQ : ℤ) * (cmatSpec 8 i.1 (255 - j.1) : ℤ) -
          2 * (D_SCALE : ℤ) * qIntM8
            ⟨i.1 / 2, by have := i.2; dsimp [H1_DIM] at *; omega⟩
            ⟨(511 - j.1) / 2, by omega⟩ := by
  by_cases h0 : i.1 < 8
  · exact checkRangeGoS1_allRows_sound 0 8 lowerCert_s1Shard0 (by omega) h0 hij
  · by_cases h1 : i.1 < 16
    · exact checkRangeGoS1_allRows_sound 8 16 lowerCert_s1Shard1 (by omega) h1 hij
    · by_cases h2 : i.1 < 25
      · exact checkRangeGoS1_allRows_sound 16 25 lowerCert_s1Shard2 (by omega) h2 hij
      · by_cases h3 : i.1 < 34
        · exact checkRangeGoS1_allRows_sound 25 34 lowerCert_s1Shard3 (by omega) h3 hij
        · by_cases h4 : i.1 < 43
          · exact checkRangeGoS1_allRows_sound 34 43 lowerCert_s1Shard4 (by omega) h4 hij
          · by_cases h5 : i.1 < 53
            · exact checkRangeGoS1_allRows_sound 43 53 lowerCert_s1Shard5 (by omega) h5 hij
            · by_cases h6 : i.1 < 64
              · exact checkRangeGoS1_allRows_sound 53 64 lowerCert_s1Shard6 (by omega) h6 hij
              · by_cases h7 : i.1 < 75
                · exact checkRangeGoS1_allRows_sound 64 75 lowerCert_s1Shard7 (by omega) h7 hij
                · by_cases h8 : i.1 < 86
                  · exact checkRangeGoS1_allRows_sound 75 86 lowerCert_s1Shard8 (by omega) h8 hij
                  · by_cases h9 : i.1 < 99
                    · exact checkRangeGoS1_allRows_sound 86 99 lowerCert_s1Shard9 (by omega) h9 hij
                    · by_cases h10 : i.1 < 113
                      · exact checkRangeGoS1_allRows_sound 99 113 lowerCert_s1Shard10 (by omega) h10 hij
                      · by_cases h11 : i.1 < 128
                        · exact checkRangeGoS1_allRows_sound 113 128 lowerCert_s1Shard11 (by omega) h11 hij
                        · by_cases h12 : i.1 < 145
                          · exact checkRangeGoS1_allRows_sound 128 145 lowerCert_s1Shard12 (by omega) h12 hij
                          · by_cases h13 : i.1 < 165
                            · exact checkRangeGoS1_allRows_sound 145 165 lowerCert_s1Shard13 (by omega) h13 hij
                            · by_cases h14 : i.1 < 192
                              · exact checkRangeGoS1_allRows_sound 165 192 lowerCert_s1Shard14 (by omega) h14 hij
                              · exact checkRangeGoS1_allRows_sound 192 256 lowerCert_s1Shard15 (by omega) i.2 hij

private lemma dot_symm {h : ℕ} (L : Fin h → Fin h → ℤ) (i j : Fin h) :
    ∑ k : Fin h, L i k * L j k = ∑ k : Fin h, L j k * L i k :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma targetMat0_centrosym (u v : Fin (2 * H0_DIM)) :
    targetMat0 ⟨2 * H0_DIM - 1 - u.1, by omega⟩ ⟨2 * H0_DIM - 1 - v.1, by omega⟩ =
      targetMat0 u v := by
  unfold targetMat0
  congr 1; congr 1
  exact qIntM8_centrosym u v

private lemma targetMat1_centrosym (a b : Fin (2 * H1_DIM)) :
    targetMat1 ⟨2 * H1_DIM - 1 - a.1, by omega⟩ ⟨2 * H1_DIM - 1 - b.1, by omega⟩ =
      targetMat1 a b := by
  have ha512 : a.1 < 512 := a.2
  have hb512 : b.1 < 512 := b.2
  have hltQ : ltQInt 8 qIntM8 ⟨511 - a.1, by omega⟩ ⟨511 - b.1, by omega⟩ =
      ltQInt 8 qIntM8 a b := by
    unfold ltQInt
    have hdiva : (511 - a.1) / 2 = 255 - a.1 / 2 := by omega
    have hdivb : (511 - b.1) / 2 = 255 - b.1 / 2 := by omega
    have hbase : qIntM8 ⟨(511 - a.1) / 2, by omega⟩ ⟨(511 - b.1) / 2, by omega⟩ =
        qIntM8 ⟨a.1 / 2, by omega⟩ ⟨b.1 / 2, by omega⟩ := by
      have ha' : (⟨(511 - a.1) / 2, by omega⟩ : Fin 256) = ⟨255 - a.1 / 2, by omega⟩ := by
        apply Fin.ext; dsimp only; exact hdiva
      have hb' : (⟨(511 - b.1) / 2, by omega⟩ : Fin 256) = ⟨255 - b.1 / 2, by omega⟩ := by
        apply Fin.ext; dsimp only; exact hdivb
      rw [ha', hb']
      exact qIntM8_centrosym ⟨a.1 / 2, by omega⟩ ⟨b.1 / 2, by omega⟩
    dsimp only []
    split_ifs <;> try omega
    · have h1 : (⟨511 - a.1, by omega⟩ : Fin 256) = ⟨255 - (a.1 - 256), by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      have h2 : (⟨511 - b.1, by omega⟩ : Fin 256) = ⟨255 - (b.1 - 256), by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      have hq : qIntM8 ⟨511 - a.1, by omega⟩ ⟨511 - b.1, by omega⟩ =
          qIntM8 ⟨a.1 - 2 ^ 8, by omega⟩ ⟨b.1 - 2 ^ 8, by omega⟩ := by
        rw [h1, h2]; exact qIntM8_centrosym ⟨a.1 - 256, by omega⟩ ⟨b.1 - 256, by omega⟩
      rw [hbase, hq]
    · have h1 : (⟨511 - a.1 - 2 ^ 8, by omega⟩ : Fin 256) = ⟨255 - a.1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      have h2 : (⟨511 - b.1 - 2 ^ 8, by omega⟩ : Fin 256) = ⟨255 - b.1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      have hq : qIntM8 ⟨511 - a.1 - 2 ^ 8, by omega⟩ ⟨511 - b.1 - 2 ^ 8, by omega⟩ =
          qIntM8 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
        rw [h1, h2]; exact qIntM8_centrosym ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
      rw [hbase, hq]
    all_goals exact hbase
  have hcExt :
      (if 511 - a.1 < 256 ∧ 256 ≤ 511 - b.1 then cmatSpec 8 (511 - a.1) (511 - b.1 - 256)
       else if 256 ≤ 511 - a.1 ∧ 511 - b.1 < 256 then cmatSpec 8 (511 - b.1) (511 - a.1 - 256)
       else 0) =
      (if a.1 < 256 ∧ 256 ≤ b.1 then cmatSpec 8 a.1 (b.1 - 256)
       else if 256 ≤ a.1 ∧ b.1 < 256 then cmatSpec 8 b.1 (a.1 - 256)
       else 0) := by
    by_cases ha : a.1 < 256 <;> by_cases hb : b.1 < 256
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      have hsub1 : 511 - a.1 - 256 = 255 - a.1 := by omega
      have hsub2 : 511 - b.1 = 255 - (b.1 - 256) := by omega
      rw [hsub1, hsub2]
      have hsym := cmatSpec_symm_rev (m := 8) (i := 255 - (b.1 - 256)) (j := a.1)
        (by omega) (by omega)
      simpa [show 255 - (255 - (b.1 - 256)) = b.1 - 256 by omega] using hsym
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have hsub1 : 511 - b.1 - 256 = 255 - b.1 := by omega
      have hsub2 : 511 - a.1 = 255 - (a.1 - 256) := by omega
      rw [hsub1, hsub2]
      have hsym := cmatSpec_symm_rev (m := 8) (i := 255 - (a.1 - 256)) (j := b.1)
        (by omega) (by omega)
      simpa [show 255 - (255 - (a.1 - 256)) = a.1 - 256 by omega] using hsym
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold targetMat1
  dsimp only [H1_DIM]
  change (Q_DEN_M8 : ℤ) + (D_SQ : ℤ) *
      ((if 511 - a.1 < 256 ∧ 256 ≤ 511 - b.1 then cmatSpec 8 (511 - a.1) (511 - b.1 - 256)
        else if 256 ≤ 511 - a.1 ∧ 511 - b.1 < 256 then cmatSpec 8 (511 - b.1) (511 - a.1 - 256)
        else 0 : ℕ) : ℤ) -
      2 * (D_SCALE : ℤ) * ltQInt 8 qIntM8 ⟨511 - a.1, by omega⟩ ⟨511 - b.1, by omega⟩ = _
  rw [hltQ, hcExt]

/-- **Kernel-verified root copositivity inequality (`S₀`, `256 × 256`)**:
for every nonnegative `z : Fin (2 ^ 8) → ℝ`,
`P_NUM_M8 * (∑ u, z u)² ≤ 2 * D_SCALE * ∑ u, ∑ v, qIntM8 u v * z u * z v`. -/
theorem lowerCertM8_root_quadForm (z : Fin (2 ^ 8) → ℝ) (hz : ∀ u, 0 ≤ z u) :
    (P_NUM_M8 : ℝ) * (∑ u : Fin (2 ^ 8), z u) ^ 2 ≤
      2 * (D_SCALE : ℝ) * ∑ u : Fin (2 ^ 8), ∑ v : Fin (2 ^ 8), (qIntM8 u v : ℝ) * z u * z v := by
  have hA : ∀ i j : Fin H0_DIM,
      (∑ k : Fin H0_DIM, lowerCertL0p i k * lowerCertL0p j k) +
        (∑ k : Fin H0_DIM, lowerCertL0m i k * lowerCertL0m j k) ≤
          targetMat0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
    intro i j
    rcases le_total i.1 j.1 with hij | hji
    · exact (s0_pair_le hij).1
    · rw [dot_symm lowerCertL0p i j, dot_symm lowerCertL0m i j]
      have h := (s0_pair_le hji).1
      have hi128 : i.1 < 128 := i.2
      have hj128 : j.1 < 128 := j.2
      unfold targetMat0 at h ⊢
      have hq : qIntM8 ⟨j.1, by omega⟩ ⟨i.1, by omega⟩ = qIntM8 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ :=
        qIntM8_symm _ _
      exact hq ▸ h
  have hB : ∀ i j : Fin H0_DIM,
      (∑ k : Fin H0_DIM, lowerCertL0p i k * lowerCertL0p j k) -
        (∑ k : Fin H0_DIM, lowerCertL0m i k * lowerCertL0m j k) ≤
          targetMat0 ⟨i.1, by omega⟩ ⟨2 * H0_DIM - 1 - j.1, by omega⟩ := by
    intro i j
    rcases le_total i.1 j.1 with hij | hji
    · exact (s0_pair_le hij).2
    · rw [dot_symm lowerCertL0p i j, dot_symm lowerCertL0m i j]
      have h := (s0_pair_le hji).2
      have hi128 : i.1 < 128 := i.2
      have hj128 : j.1 < 128 := j.2
      have hq : qIntM8 ⟨j.1, by omega⟩ ⟨255 - i.1, by omega⟩ =
          qIntM8 ⟨i.1, by omega⟩ ⟨255 - j.1, by omega⟩ := by
        rw [qIntM8_symm]
        have hc := qIntM8_centrosym ⟨255 - i.1, by omega⟩ ⟨j.1, by omega⟩
        have hi' : (⟨255 - (255 - i.1), by omega⟩ : Fin 256) = ⟨i.1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hi'] at hc; exact hc.symm
      unfold targetMat0 at h ⊢
      exact hq ▸ h
  have hnn := centrosym_quadForm_nonneg targetMat0 targetMat0_centrosym
    lowerCertL0p lowerCertL0m hA hB z hz
  have hexp :
      (∑ u : Fin (2 * H0_DIM), ∑ v : Fin (2 * H0_DIM), (targetMat0 u v : ℝ) * z u * z v) =
        2 * (D_SCALE : ℝ) * (∑ u : Fin (2 ^ 8), ∑ v : Fin (2 ^ 8), (qIntM8 u v : ℝ) * z u * z v) -
          (P_NUM_M8 : ℝ) * (∑ u : Fin (2 ^ 8), z u) ^ 2 := by
    have hsq : (∑ u : Fin (2 ^ 8), z u) ^ 2 =
        ∑ u : Fin (2 ^ 8), ∑ v : Fin (2 ^ 8), z u * z v := by
      rw [sq, Finset.sum_mul_sum]
    rw [hsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [targetMat0, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    ring
  linarith

/-- **Kernel-verified Bellman step copositivity inequality (`S₁`, `512 × 512`)**:
for every nonnegative `z : Fin (2 ^ 9) → ℝ`,
`2 * D_SCALE * ∑ a, ∑ b, (ltQInt 8 qIntM8 a b : ℝ) * z a * z b ≤ Q_DEN_M8 * ∑ a, ∑ b, f1Real 8 a b * z a * z b`. -/
theorem lowerCertM8_step_quadForm (z : Fin (2 ^ 9) → ℝ) (hz : ∀ a, 0 ≤ z a) :
    2 * (D_SCALE : ℝ) * ∑ a : Fin (2 ^ 9), ∑ b : Fin (2 ^ 9),
        (ltQInt 8 qIntM8 a b : ℝ) * z a * z b ≤
      (Q_DEN_M8 : ℝ) * ∑ a : Fin (2 ^ 9), ∑ b : Fin (2 ^ 9),
        f1Real 8 a b * z a * z b := by
  have hTA : ∀ i j : Fin H1_DIM,
      targetMat1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
        (Q_DEN_M8 : ℤ) - 2 * (D_SCALE : ℤ) *
          (qIntM8 ⟨i.1 / 2, by have := i.2; dsimp [H1_DIM] at *; omega⟩
            ⟨j.1 / 2, by have := j.2; dsimp [H1_DIM] at *; omega⟩ - qIntM8 i j) := by
    intro i j
    have hi : i.1 < 256 := i.2
    have hj : j.1 < 256 := j.2
    unfold targetMat1 ltQInt
    dsimp only []
    split_ifs <;> try omega
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rfl
  have hTB : ∀ i j : Fin H1_DIM,
      targetMat1 ⟨i.1, by omega⟩ ⟨2 * H1_DIM - 1 - j.1, by omega⟩ =
        (Q_DEN_M8 : ℤ) + (D_SQ : ℤ) * (cmatSpec 8 i.1 (255 - j.1) : ℤ) -
          2 * (D_SCALE : ℤ) * qIntM8 ⟨i.1 / 2, by have := i.2; dsimp [H1_DIM] at *; omega⟩
            ⟨(511 - j.1) / 2, by omega⟩ := by
    intro i j
    have hi : i.1 < 256 := i.2
    have hj : j.1 < 256 := j.2
    have h511 : 2 * H1_DIM - 1 - j.1 = 511 - j.1 := rfl
    unfold targetMat1 ltQInt
    dsimp only []
    split_ifs <;> try omega
    rw [show 2 * H1_DIM - 1 - j.1 - 256 = 255 - j.1 by rw [h511]; omega]
    rfl
  have hA : ∀ i j : Fin H1_DIM,
      (∑ k : Fin H1_DIM, lowerCertL1p i k * lowerCertL1p j k) +
        (∑ k : Fin H1_DIM, lowerCertL1m i k * lowerCertL1m j k) ≤
          targetMat1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
    intro i j
    rw [hTA i j]
    rcases le_total i.1 j.1 with hij | hji
    · exact (s1_pair_le hij).1
    · rw [dot_symm lowerCertL1p i j, dot_symm lowerCertL1m i j]
      have h := (s1_pair_le hji).1
      rw [qIntM8_symm ⟨j.1 / 2, _⟩ ⟨i.1 / 2, _⟩, qIntM8_symm j i] at h
      exact h
  have hB : ∀ i j : Fin H1_DIM,
      (∑ k : Fin H1_DIM, lowerCertL1p i k * lowerCertL1p j k) -
        (∑ k : Fin H1_DIM, lowerCertL1m i k * lowerCertL1m j k) ≤
          targetMat1 ⟨i.1, by omega⟩ ⟨2 * H1_DIM - 1 - j.1, by omega⟩ := by
    intro i j
    rw [hTB i j]
    rcases le_total i.1 j.1 with hij | hji
    · exact (s1_pair_le hij).2
    · rw [dot_symm lowerCertL1p i j, dot_symm lowerCertL1m i j]
      have h := (s1_pair_le hji).2
      have hi256 : i.1 < 256 := i.2
      have hj256 : j.1 < 256 := j.2
      have hc : cmatSpec 8 j.1 (255 - i.1) = cmatSpec 8 i.1 (255 - j.1) :=
        cmatSpec_symm_rev (m := 8) j.2 i.2
      have hq : qIntM8 ⟨j.1 / 2, by omega⟩ ⟨(511 - i.1) / 2, by omega⟩ =
          qIntM8 ⟨i.1 / 2, by omega⟩ ⟨(511 - j.1) / 2, by omega⟩ := by
        rw [qIntM8_symm]
        have hcs := qIntM8_centrosym ⟨(511 - i.1) / 2, by omega⟩ ⟨j.1 / 2, by omega⟩
        have hi' : (⟨255 - (511 - i.1) / 2, by omega⟩ : Fin 256) = ⟨i.1 / 2, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        have hj' : (⟨255 - j.1 / 2, by omega⟩ : Fin 256) = ⟨(511 - j.1) / 2, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hi', hj'] at hcs; exact hcs.symm
      rw [hc, hq] at h
      exact h
  have hnn := centrosym_quadForm_nonneg targetMat1 targetMat1_centrosym
    lowerCertL1p lowerCertL1m hA hB z hz
  have h2d2_le : 2 * (D_SQ : ℝ) ≤ (Q_DEN_M8 : ℝ) := by
    norm_num [D_SQ, Q_DEN_M8]
  have hdom : ∀ a b : Fin (2 ^ 9),
      (targetMat1 a b : ℝ) ≤
        (Q_DEN_M8 : ℝ) * f1Real 8 a b - 2 * (D_SCALE : ℝ) * (ltQInt 8 qIntM8 a b : ℝ) := by
    intro a b
    unfold targetMat1 f1Real
    dsimp only []
    have h256 : (2 ^ 8 : ℕ) = 256 := rfl
    rw [h256]
    by_cases h1 : a.1 < 256 ∧ 256 ≤ b.1
    · rw [ite_eq_left h1, ite_eq_left h1]
      push_cast
      have hc0 : (0 : ℝ) ≤ (cmatSpec 8 a.1 (b.1 - 256) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · by_cases h2 : 256 ≤ a.1 ∧ b.1 < 256
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
        push_cast
        have hc0 : (0 : ℝ) ≤ (cmatSpec 8 b.1 (a.1 - 256) : ℝ) := Nat.cast_nonneg _
        nlinarith
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
        push_cast
        linarith
  have hsum_le :
      (∑ a : Fin (2 * H1_DIM), ∑ b : Fin (2 * H1_DIM), (targetMat1 a b : ℝ) * z a * z b) ≤
        (Q_DEN_M8 : ℝ) * (∑ a : Fin (2 ^ 9), ∑ b : Fin (2 ^ 9), f1Real 8 a b * z a * z b) -
          2 * (D_SCALE : ℝ) * (∑ a : Fin (2 ^ 9), ∑ b : Fin (2 ^ 9),
            (ltQInt 8 qIntM8 a b : ℝ) * z a * z b) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hz_ab : 0 ≤ z a * z b := mul_nonneg (hz a) (hz b)
    have hd := mul_le_mul_of_nonneg_right (hdom a b) hz_ab
    linarith
  linarith

end MathCS.SymmetricRendezvous
