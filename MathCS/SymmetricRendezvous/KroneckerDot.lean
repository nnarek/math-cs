module

public import MathCS.SymmetricRendezvous.LowerCertData0
public import MathCS.SymmetricRendezvous.LowerCertData1
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Soundness of Generic Kronecker Dot Products and `m = 8` Bellman SDP Checkers

Universal `kronecker_dot_eq` and compact Horner row-unpacker soundness adapted from
`PALOMAR-2026-12-05-000052` (`truth-mines/alpern-symmetric-rendezvous@2910f0374225`,
`AlpernRendezvous/KroneckerDot.lean`, MIT License, Copyright (c) 2026 Toru Tanaka).

Proves:
* `kronecker_dot_eq`: exact carry-free GMP `Nat.mul` / `Nat.div` / `Nat.mod` dot product.
* `unpackRowG_spec_P`, `unpackRowG_spec_Q`, `unpackRowG_spec_S`: soundness of the generic
  compact triangular row unpacker used by both `S₀` (`dim = 128`) and `S₁` (`dim = 256`).
* `qBA_symm`, `qBB_symm`, `qB256_symm`, `qB256_centrosym`: exact symmetries of the packed
  potential matrix `Q`.
* `wordDisp`, `cmatSpec`, `cmatFast_eq_cmatSpec`: soundness of the shifted-trajectory
  closing-time evaluator `cmatFast` against the mathematical closing-time lower bound `C_m`.
* `checkRangeGoS0_allRows_sound`, `checkRangeGoS1_allRows_sound`: soundness of all parallel
  `decide +kernel` shards for both `S₀` and `S₁`.
* `centrosym_quadForm_nonneg`: 15-line proof that entrywise inequalities
  `L₊ L₊ᵀ + L₋ L₋ᵀ ≤ T_A` and `L₊ L₊ᵀ - L₋ L₋ᵀ ≤ T_B` certify copositivity
  `0 ≤ zᵀ T z` for every nonnegative vector `z : Fin (2 * h) → ℝ` (no stored `N₀, N₁`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathCS.SymmetricRendezvous

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private lemma nat_ble_eq_false (a b : ℕ) : Nat.ble a b = false ↔ ¬ a ≤ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]

private lemma nat_beq_eq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  Iff.of_eq Nat.beq_eq

private lemma nat_beq_eq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, nat_beq_eq_true]

/-! ## Universal Kronecker Dot-Product Soundness -/

private lemma sum_range_mul_pow_lt {R : ℕ} (m : ℕ) (c : ℕ → ℕ) (hc : ∀ e < m, c e < R) :
    ∑ e ∈ Finset.range m, c e * R ^ e < R ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hprev : ∑ e ∈ Finset.range m, c e * R ^ e < R ^ m :=
      ih (fun e he => hc e (Nat.lt_succ_of_lt he))
    have hcm : c m + 1 ≤ R := hc m (Nat.lt_succ_self m)
    calc (∑ e ∈ Finset.range m, c e * R ^ e) + c m * R ^ m
        < R ^ m + c m * R ^ m := Nat.add_lt_add_right hprev _
      _ = (c m + 1) * R ^ m := by ring
      _ ≤ R * R ^ m := Nat.mul_le_mul_right _ hcm

/-- Universal Kronecker `Nat.mul` / `Nat.div` / `Nat.mod` dot-product theorem:
packing `a` ascending and `b` descending in radix `R > K * U^2` recovers `∑ k, a k * b k`
at slot `K - 1` without carry interference. -/
theorem kronecker_dot_eq {K U R : ℕ} (hK : 1 ≤ K) (hR : K * U * U < R)
    (a b : Fin K → ℕ) (ha : ∀ k, a k < U) (hb : ∀ k, b k < U) :
    ((∑ k : Fin K, a k * R ^ k.1) * (∑ k : Fin K, b k * R ^ (K - 1 - k.1)) / R ^ (K - 1)) % R =
      ∑ k : Fin K, a k * b k := by
  have hR_pos : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hR
  have hpow_pos : 0 < R ^ (K - 1) := pow_pos hR_pos _
  let f : Fin K × Fin K → ℕ := fun p => (a p.1 * b p.2) * R ^ (p.1.1 + (K - 1 - p.2.1))
  have hexpand :
      (∑ k : Fin K, a k * R ^ k.1) * (∑ k : Fin K, b k * R ^ (K - 1 - k.1)) =
        ∑ p : Fin K × Fin K, f p := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [f]; rw [pow_add]; ring
  let sLow : Finset (Fin K × Fin K) := Finset.univ.filter (fun p => p.1.1 < p.2.1)
  let sDiag : Finset (Fin K × Fin K) := Finset.univ.filter (fun p => p.1.1 = p.2.1)
  let sHigh : Finset (Fin K × Fin K) := Finset.univ.filter (fun p => p.2.1 < p.1.1)
  have hpart : ∑ p : Fin K × Fin K, f p =
      (∑ p ∈ sLow, f p) + (∑ p ∈ sDiag, f p) + (∑ p ∈ sHigh, f p) := by
    have hdisj1 : Disjoint sLow sDiag := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [sLow, sDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; omega
    have hdisj2 : Disjoint (sLow ∪ sDiag) sHigh := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [sLow, sDiag, sHigh, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp2; omega
    have hunion : sLow ∪ sDiag ∪ sHigh = Finset.univ := by
      ext p
      simp only [sLow, sDiag, sHigh, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
  have hdiag : ∑ p ∈ sDiag, f p = (∑ k : Fin K, a k * b k) * R ^ (K - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h1
      simp only [sDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hval : p₁.1.1 = p₂.1.1 := congrArg Fin.val h1
      ext
      · exact hval
      · omega
    · intro k _; exact ⟨(k, k), by simp [sDiag], rfl⟩
    · intro p hp
      simp only [sDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hpeq : p.1 = p.2 := Fin.ext hp
      have hexp : p.1.1 + (K - 1 - p.2.1) = K - 1 := by have := p.2.2; omega
      dsimp [f]; rw [hexp, hpeq]
  have hhigh : ∃ H : ℕ, ∑ p ∈ sHigh, f p = H * R * R ^ (K - 1) := by
    refine ⟨∑ p ∈ sHigh, (a p.1 * b p.2) * R ^ (p.1.1 - p.2.1 - 1), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [sHigh, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hexp : p.1.1 + (K - 1 - p.2.1) = (p.1.1 - p.2.1 - 1) + 1 + (K - 1) := by
      have := p.1.2; have := p.2.2; omega
    dsimp [f]; rw [hexp, pow_add, pow_add, pow_one]; ring
  have hlow : ∑ p ∈ sLow, f p < R ^ (K - 1) := by
    let g : Fin K × Fin K → ℕ := fun p => p.1.1 + (K - 1 - p.2.1)
    let coeff : ℕ → ℕ := fun e => ∑ p ∈ sLow.filter (fun p => g p = e), a p.1 * b p.2
    have hgroup : ∑ p ∈ sLow, f p = ∑ e ∈ Finset.range (K - 1), coeff e * R ^ e := by
      have hmaps : ∀ p ∈ sLow, g p ∈ Finset.range (K - 1) := by
        intro p hp
        simp only [sLow, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_range]; dsimp [g]; have := p.2.2; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [coeff]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      dsimp [f, g] at hp ⊢; rw [hp.2]
    rw [hgroup]
    refine sum_range_mul_pow_lt (K - 1) coeff fun e _ => ?_
    have hcard : (sLow.filter (fun p => g p = e)).card ≤ K := by
      have hinj : Set.InjOn Prod.fst (sLow.filter (fun p => g p = e) : Set (Fin K × Fin K)) := by
        intro p₁ hp₁ p₂ hp₂ hfst
        simp only [Finset.mem_coe, Finset.mem_filter, sLow, Finset.mem_univ, true_and] at hp₁ hp₂
        dsimp [g] at hp₁ hp₂
        have h1 : p₁.1.1 = p₂.1.1 := congrArg Fin.val hfst
        have := p₁.2.2; have := p₂.2.2
        ext
        · exact h1
        · omega
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_univ _).trans (by simp)
    have hterm : ∀ p ∈ sLow.filter (fun p => g p = e), a p.1 * b p.2 ≤ U * U := fun p _ =>
      Nat.mul_le_mul (le_of_lt (ha p.1)) (le_of_lt (hb p.2))
    calc coeff e
        ≤ ∑ _p ∈ sLow.filter (fun p => g p = e), U * U := Finset.sum_le_sum hterm
      _ = (sLow.filter (fun p => g p = e)).card * (U * U) := by simp
      _ ≤ K * (U * U) := Nat.mul_le_mul_right _ hcard
      _ = K * U * U := by ring
      _ < R := hR
  have hD_lt : ∑ k : Fin K, a k * b k < R := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)), a k * b k ≤ U * U := fun k _ =>
      Nat.mul_le_mul (le_of_lt (ha k)) (le_of_lt (hb k))
    calc ∑ k : Fin K, a k * b k
        ≤ ∑ _k : Fin K, U * U := Finset.sum_le_sum hterm
      _ = K * (U * U) := by simp
      _ = K * U * U := by ring
      _ < R := hR
  obtain ⟨H, hH⟩ := hhigh
  set D := ∑ k : Fin K, a k * b k
  set L := ∑ p ∈ sLow, f p
  rw [hexpand, hpart, hdiag, hH]
  have hcombine : L + D * R ^ (K - 1) + H * R * R ^ (K - 1) = L + (D + H * R) * R ^ (K - 1) := by
    ring
  rw [hcombine, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlow, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hD_lt]

/-! ## Generic Compact Row Unpacker Soundness -/

lemma unpackBiasedG_lt {mBias cBase : ℕ} (hm : mBias < cBase) (compact len k : ℕ) :
    unpackBiasedG mBias cBase compact len k < cBase := by
  unfold unpackBiasedG
  split_ifs
  · exact Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) hm)
  · exact hm

lemma unpackEntryG_add_bias (dim mBias cBase compact len : ℕ) (k : Fin dim) :
    unpackEntryG dim mBias cBase compact len k + (mBias : ℤ) =
      (unpackBiasedG mBias cBase compact len k.1 : ℤ) := by
  unfold unpackEntryG unpackBiasedG
  split_ifs
  · simp only [Int.ofNat_eq_natCast]; omega
  · omega

private lemma unpackExtractG_spec (cBase rBase k cur : ℕ) (rev : List ℕ) (qAcc sAcc : ℕ) :
    let res := unpackExtractG cBase rBase k cur rev qAcc sAcc
    res.1 = ((List.range k).map (fun j => (cur / cBase ^ j) % cBase)).reverse ++ rev ∧
    res.2.1 = qAcc * rBase ^ k +
      ∑ j ∈ Finset.range k, ((cur / cBase ^ j) % cBase) * rBase ^ (k - 1 - j) ∧
    res.2.2 = sAcc + ∑ j ∈ Finset.range k, (cur / cBase ^ j) % cBase := by
  induction k generalizing cur rev qAcc sAcc with
  | zero => simp [unpackExtractG]
  | succ k ih =>
    simp only [unpackExtractG, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have hshift : ∀ j : ℕ, (cur / cBase) / cBase ^ j = cur / cBase ^ (j + 1) := by
      intro j; rw [Nat.div_div_eq_div_mul, pow_succ']
    obtain ⟨h1, h2, h3⟩ := ih (cur / cBase) (cur % cBase :: rev)
      (qAcc * rBase + cur % cBase) (sAcc + cur % cBase)
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      simp only [pow_zero, Nat.div_one]
      have hmap : List.map (fun j => cur / cBase / cBase ^ j % cBase) (List.range k) =
          List.map (fun j => cur / cBase ^ (j + 1) % cBase) (List.range k) :=
        List.map_congr_left fun j _ => by rw [hshift]
      simp only [Function.comp_def, hmap]
    · rw [h2, Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, Nat.sub_zero]
      have hsum : ∑ j ∈ Finset.range k,
            ((cur / cBase) / cBase ^ j % cBase) * rBase ^ (k - 1 - j) =
          ∑ j ∈ Finset.range k,
            (cur / cBase ^ (j + 1) % cBase) * rBase ^ (k + 1 - 1 - (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hshift]; congr 2; omega
      rw [hsum, show k + 1 - 1 = k by omega, pow_succ']; ring
    · rw [h3, Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one]
      have hsum : ∑ j ∈ Finset.range k, (cur / cBase) / cBase ^ j % cBase =
          ∑ j ∈ Finset.range k, cur / cBase ^ (j + 1) % cBase :=
        Finset.sum_congr rfl fun j _ => by rw [hshift]
      rw [hsum]; ring

private lemma unpackPadG_spec (mBias rBase m qAcc pAcc : ℕ) :
    (unpackPadG mBias rBase m qAcc pAcc).1 =
      qAcc * rBase ^ m + ∑ j ∈ Finset.range m, mBias * rBase ^ j ∧
    (unpackPadG mBias rBase m qAcc pAcc).2 =
      pAcc * rBase ^ m + ∑ j ∈ Finset.range m, mBias * rBase ^ j := by
  induction m generalizing qAcc pAcc with
  | zero => simp [unpackPadG]
  | succ m ih =>
    simp only [unpackPadG, nat_add_eq, nat_mul_eq]
    obtain ⟨h1, h2⟩ := ih (qAcc * rBase + mBias) (pAcc * rBase + mBias)
    constructor
    · rw [h1, Finset.sum_range_succ, pow_succ']; ring
    · rw [h2, Finset.sum_range_succ, pow_succ']; ring

private lemma unpackBuildPG_append (rBase pAcc : ℕ) (xs ys : List ℕ) :
    unpackBuildPG rBase pAcc (xs ++ ys) = unpackBuildPG rBase (unpackBuildPG rBase pAcc xs) ys := by
  induction xs generalizing pAcc with
  | nil => rfl
  | cons _ _ ih => exact ih _

private lemma unpackBuildPG_reverse_map (rBase pAcc : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    unpackBuildPG rBase pAcc ((List.range n).map f).reverse =
      pAcc * rBase ^ n + ∑ j ∈ Finset.range n, f j * rBase ^ j := by
  induction n generalizing f pAcc with
  | zero => simp [unpackBuildPG]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
      unpackBuildPG_append]
    simp only [unpackBuildPG, nat_add_eq, nat_mul_eq, Function.comp_def]
    rw [ih pAcc (fun j => f (j + 1)), Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hmul : (∑ j ∈ Finset.range n, f (j + 1) * rBase ^ j) * rBase =
        ∑ j ∈ Finset.range n, f (j + 1) * rBase ^ (j + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    rw [add_mul, hmul, pow_succ]; ring

private lemma sum_range_split_add {m n : ℕ} (hmn : m ≤ n) (g : ℕ → ℕ) :
    ∑ k ∈ Finset.range n, g k =
      (∑ j ∈ Finset.range m, g j) + ∑ j ∈ Finset.range (n - m), g (m + j) := by
  conv_lhs => rw [← Nat.add_sub_of_le hmn, Finset.sum_range_add]

lemma unpackRowG_spec_P (dim mBias cBase rBase compact len : ℕ) (hlen : len ≤ dim) :
    (unpackRowG dim mBias cBase rBase compact len).1 =
      ∑ k : Fin dim, unpackBiasedG mBias cBase compact len k.1 * rBase ^ k.1 := by
  have hext := unpackExtractG_spec cBase rBase len compact [] 0 0
  have hrev : (unpackExtractG cBase rBase len compact [] 0 0).1 =
      ((List.range len).map (fun j => (compact / cBase ^ j) % cBase)).reverse := by
    simpa using hext.1
  have hpad := unpackPadG_spec mBias rBase (dim - len)
    (unpackExtractG cBase rBase len compact [] 0 0).2.1 0
  have hpPad : (unpackPadG mBias rBase (dim - len)
      (unpackExtractG cBase rBase len compact [] 0 0).2.1 0).2 =
      ∑ j ∈ Finset.range (dim - len), mBias * rBase ^ j := by
    simpa using hpad.2
  change unpackBuildPG rBase
      (unpackPadG mBias rBase (dim - len)
        (unpackExtractG cBase rBase len compact [] 0 0).2.1 0).2
      (unpackExtractG cBase rBase len compact [] 0 0).1 = _
  rw [hrev, unpackBuildPG_reverse_map, hpPad,
    Fin.sum_univ_eq_sum_range (fun j => unpackBiasedG mBias cBase compact len j * rBase ^ j),
    sum_range_split_add hlen]
  have hlow : ∑ j ∈ Finset.range len, unpackBiasedG mBias cBase compact len j * rBase ^ j =
      ∑ j ∈ Finset.range len, (compact / cBase ^ j % cBase) * rBase ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj; simp [unpackBiasedG, hj]
  have hhi : ∑ j ∈ Finset.range (dim - len),
        unpackBiasedG mBias cBase compact len (len + j) * rBase ^ (len + j) =
      (∑ j ∈ Finset.range (dim - len), mBias * rBase ^ j) * rBase ^ len := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (len + j < len) := by omega
    simp only [unpackBiasedG, hnot, ite_false]
    rw [pow_add]; ring
  rw [hlow, hhi, add_comm]

lemma unpackRowG_spec_Q (dim mBias cBase rBase compact len : ℕ) (hlen : len ≤ dim) :
    (unpackRowG dim mBias cBase rBase compact len).2.1 =
      ∑ k : Fin dim, unpackBiasedG mBias cBase compact len k.1 * rBase ^ (dim - 1 - k.1) := by
  have hext := unpackExtractG_spec cBase rBase len compact [] 0 0
  have hq0 : (unpackExtractG cBase rBase len compact [] 0 0).2.1 =
      ∑ j ∈ Finset.range len, ((compact / cBase ^ j) % cBase) * rBase ^ (len - 1 - j) := by
    simpa using hext.2.1
  have hpad := unpackPadG_spec mBias rBase (dim - len)
    (unpackExtractG cBase rBase len compact [] 0 0).2.1 0
  change (unpackPadG mBias rBase (dim - len)
      (unpackExtractG cBase rBase len compact [] 0 0).2.1 0).1 = _
  rw [hpad.1, hq0,
    Fin.sum_univ_eq_sum_range (fun j => unpackBiasedG mBias cBase compact len j * rBase ^ (dim - 1 - j)),
    sum_range_split_add hlen]
  have hlow : ∑ j ∈ Finset.range len,
        unpackBiasedG mBias cBase compact len j * rBase ^ (dim - 1 - j) =
      (∑ j ∈ Finset.range len, (compact / cBase ^ j % cBase) * rBase ^ (len - 1 - j)) *
        rBase ^ (dim - len) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [unpackBiasedG, hj, ite_true]
    rw [show dim - 1 - j = (len - 1 - j) + (dim - len) by omega, pow_add, mul_assoc]
  have hhi : ∑ j ∈ Finset.range (dim - len),
        unpackBiasedG mBias cBase compact len (len + j) * rBase ^ (dim - 1 - (len + j)) =
      ∑ j ∈ Finset.range (dim - len), mBias * rBase ^ j := by
    refine Finset.sum_bij (fun j _ => dim - 1 - (len + j)) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ _; rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨dim - len - 1 - m, by rw [Finset.mem_range]; omega, by omega⟩
    · intro j _; have hnot : ¬ (len + j < len) := by omega
      simp only [unpackBiasedG, hnot, ite_false]
  rw [hlow, hhi]

lemma unpackRowG_spec_S (dim mBias cBase rBase compact len : ℕ) (hlen : len ≤ dim) :
    (unpackRowG dim mBias cBase rBase compact len).2.2 =
      ∑ k : Fin dim, unpackBiasedG mBias cBase compact len k.1 := by
  have hext := unpackExtractG_spec cBase rBase len compact [] 0 0
  have hs0 : (unpackExtractG cBase rBase len compact [] 0 0).2.2 =
      ∑ j ∈ Finset.range len, (compact / cBase ^ j) % cBase := by
    simpa using hext.2.2
  change (unpackExtractG cBase rBase len compact [] 0 0).2.2 + (dim - len) * mBias = _
  rw [hs0, Fin.sum_univ_eq_sum_range (fun j => unpackBiasedG mBias cBase compact len j),
    sum_range_split_add hlen]
  have hlow : ∑ j ∈ Finset.range len, unpackBiasedG mBias cBase compact len j =
      ∑ j ∈ Finset.range len, (compact / cBase ^ j) % cBase := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj; simp [unpackBiasedG, hj]
  have hhi : ∑ j ∈ Finset.range (dim - len), unpackBiasedG mBias cBase compact len (len + j) =
      (dim - len) * mBias := by
    have : ∀ j ∈ Finset.range (dim - len),
        unpackBiasedG mBias cBase compact len (len + j) = mBias := fun j _ => by
      have hnot : ¬ (len + j < len) := by omega
      simp [unpackBiasedG, hnot]
    rw [Finset.sum_congr rfl this]; simp
  rw [hlow, hhi]

/-- Exact signed integer dot product identity from biased Kronecker `kdotG`. -/
lemma signed_dot_from_kdotG {dim mBias cBase rBase : ℕ}
    (hdim : 1 ≤ dim) (hm : mBias < cBase) (hR : dim * cBase * cBase < rBase)
    (c1 len1 c2 len2 : ℕ) (hl1 : len1 ≤ dim) (hl2 : len2 ≤ dim) :
    let u1 := unpackRowG dim mBias cBase rBase c1 len1
    let u2 := unpackRowG dim mBias cBase rBase c2 len2
    ∑ k : Fin dim,
        unpackEntryG dim mBias cBase c1 len1 k * unpackEntryG dim mBias cBase c2 len2 k =
      (kdotG (Nat.pow rBase (dim - 1)) rBase u1.1 u2.2.1 : ℤ) -
        (mBias : ℤ) * ((u1.2.2 + u2.2.2 : ℕ) : ℤ) +
        (dim : ℤ) * (mBias : ℤ) * (mBias : ℤ) := by
  intro u1 u2
  let a : Fin dim → ℕ := fun k => unpackBiasedG mBias cBase c1 len1 k.1
  let b : Fin dim → ℕ := fun k => unpackBiasedG mBias cBase c2 len2 k.1
  have hk : kdotG (Nat.pow rBase (dim - 1)) rBase u1.1 u2.2.1 = ∑ k : Fin dim, a k * b k := by
    unfold kdotG
    change (u1.1 * u2.2.1 / rBase ^ (dim - 1)) % rBase = _
    rw [unpackRowG_spec_P dim mBias cBase rBase c1 len1 hl1,
        unpackRowG_spec_Q dim mBias cBase rBase c2 len2 hl2]
    exact kronecker_dot_eq hdim hR a b
      (fun k => unpackBiasedG_lt hm c1 len1 k.1)
      (fun k => unpackBiasedG_lt hm c2 len2 k.1)
  have hs1 : u1.2.2 = ∑ k : Fin dim, a k :=
    unpackRowG_spec_S dim mBias cBase rBase c1 len1 hl1
  have hs2 : u2.2.2 = ∑ k : Fin dim, b k :=
    unpackRowG_spec_S dim mBias cBase rBase c2 len2 hl2
  rw [hk, hs1, hs2]
  have hterm : ∀ k : Fin dim,
      unpackEntryG dim mBias cBase c1 len1 k * unpackEntryG dim mBias cBase c2 len2 k =
        (a k : ℤ) * (b k : ℤ) - (mBias : ℤ) * ((a k : ℤ) + (b k : ℤ)) +
          (mBias : ℤ) * (mBias : ℤ) := by
    intro k
    have ha := unpackEntryG_add_bias dim mBias cBase c1 len1 k
    have hb := unpackEntryG_add_bias dim mBias cBase c2 len2 k
    dsimp [a, b]
    have ha' : unpackEntryG dim mBias cBase c1 len1 k =
        (unpackBiasedG mBias cBase c1 len1 k.1 : ℤ) - (mBias : ℤ) := by linarith
    have hb' : unpackEntryG dim mBias cBase c2 len2 k =
        (unpackBiasedG mBias cBase c2 len2 k.1 : ℤ) - (mBias : ℤ) := by linarith
    rw [ha', hb']; ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring_nf

/-! ## Potential Matrix `Q` Packing & Symmetries -/

lemma qExtract_eq_div_mod (x d : ℕ) :
    Nat.land (Nat.shiftRight x (Nat.mul Q_BITS d)) Q_MASK = (x / Q_BASE ^ d) % Q_BASE := by
  change (x >>> (32 * d)) &&& (2 ^ 32 - 1) = (x / (2 ^ 32) ^ d) % (2 ^ 32)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

lemma qBA_of_le {i j : ℕ} (hij : i ≤ j) :
    qBA i j = ((qUpperData.getD i (0, 0)).1 / Q_BASE ^ (j - i)) % Q_BASE := by
  unfold qBA; rw [ite_eq_left hij]; exact qExtract_eq_div_mod _ _

lemma qBB_of_le {i j : ℕ} (hij : i ≤ j) :
    qBB i j = ((qUpperData.getD i (0, 0)).2 / Q_BASE ^ (j - i)) % Q_BASE := by
  unfold qBB; rw [ite_eq_left hij]; exact qExtract_eq_div_mod _ _

lemma qBA_symm (i j : ℕ) : qBA i j = qBA j i := by
  unfold qBA
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have : i = j := le_antisymm h1 h2; subst this; rfl
    · rw [ite_eq_left h1, ite_eq_right h2]
  · have h2 : j ≤ i := by omega
    rw [ite_eq_right h1, ite_eq_left h2]

lemma qBB_symm (i j : ℕ) : qBB i j = qBB j i := by
  unfold qBB
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have : i = j := le_antisymm h1 h2; subst this; rfl
    · rw [ite_eq_left h1, ite_eq_right h2]
  · have h2 : j ≤ i := by omega
    rw [ite_eq_right h1, ite_eq_left h2]

lemma qB256_symm (u v : ℕ) : qB256 u v = qB256 v u := by
  unfold qB256
  by_cases hu : u < 128 <;> by_cases hv : v < 128 <;>
    simp only [hu, hv, ite_true, ite_false]
  · exact qBA_symm u v
  · exact qBB_symm u (255 - v)
  · exact qBB_symm (255 - u) v
  · exact qBA_symm (255 - u) (255 - v)

lemma qB256_centrosym {u v : ℕ} (hu : u < 256) (hv : v < 256) :
    qB256 (255 - u) (255 - v) = qB256 u v := by
  unfold qB256
  change (if 255 - u < 128 then
      if 255 - v < 128 then qBA (255 - u) (255 - v) else qBB (255 - u) (255 - (255 - v))
    else
      if 255 - v < 128 then qBB (255 - (255 - u)) (255 - v)
      else qBA (255 - (255 - u)) (255 - (255 - v))) =
    if u < 128 then
      if v < 128 then qBA u v else qBB u (255 - v)
    else
      if v < 128 then qBB (255 - u) v else qBA (255 - u) (255 - v)
  by_cases h1 : u < 128 <;> by_cases h2 : v < 128
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1, ite_eq_left h2,
      show 255 - (255 - u) = u by omega, show 255 - (255 - v) = v by omega]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1, ite_eq_right h2,
      show 255 - (255 - u) = u by omega]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_left h2,
      show 255 - (255 - v) = v by omega]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right h1, ite_eq_right h2]

lemma qIntM8_symm (u v : Fin 256) : qIntM8 u v = qIntM8 v u := by
  simp [qIntM8, qB256_symm]

lemma qIntM8_centrosym (u v : Fin 256) :
    qIntM8 ⟨255 - u.1, by omega⟩ ⟨255 - v.1, by omega⟩ = qIntM8 u v := by
  simp [qIntM8, qB256_centrosym u.2 v.2]

/-! ## Mathematical Closing-Time Matrix `cmatSpec` and `cmatFast` Soundness -/

/-- Step `t` (`0 ≤ t < m`) of the MSB-first `m`-bit word `u`: bit `0 ↦ +1`, bit `1 ↦ -1`. -/
def wordBit (m u t : ℕ) : Bool :=
  decide ((u / 2 ^ (m - 1 - t)) % 2 = 0)

/-- Cumulative integer displacement of `m`-bit word `u` after `t` steps (`0 ≤ t ≤ m`). -/
def wordDisp (m u : ℕ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => wordDisp m u t + (if wordBit m u t then 1 else -1)

/-- Bitwise complement `2^m - 1 - u` negates every step for `u < 2^m`. -/
lemma wordBit_compl {m u t : ℕ} (hu : u < 2 ^ m) (ht : t < m) :
    wordBit m (2 ^ m - 1 - u) t = !wordBit m u t := by
  unfold wordBit
  set k := m - 1 - t
  have hk : k < m := by omega
  have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  have hsub : (2 ^ m - 1 - u) / 2 ^ k = 2 ^ (m - k) - 1 - u / 2 ^ k := by
    have h1 : 2 ^ k > 0 := pow_pos (by norm_num) k
    have h2 : u / 2 ^ k < 2 ^ (m - k) := by
      rw [Nat.div_lt_iff_lt_mul h1, ← hpow]; exact hu
    have h3 : (2 ^ m - 1 - u) =
        (2 ^ (m - k) - 1 - u / 2 ^ k) * 2 ^ k + (2 ^ k - 1 - u % 2 ^ k) := by
      let A := 2 ^ (m - k)
      let B := 2 ^ k
      let q := u / 2 ^ k
      let r := u % 2 ^ k
      have hA : 1 ≤ A := by
        dsimp [A]
        exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
      have hq : q ≤ A - 1 := by dsimp [q, A]; omega
      have hmul : (A - 1 - q) * B + q * B = (A - 1) * B := by
        calc
          (A - 1 - q) * B + q * B = ((A - 1 - q) + q) * B := by rw [← Nat.add_mul]
          _ = (A - 1) * B := by rw [Nat.sub_add_cancel hq]
      have h2m : (A - 1) * B + B = 2 ^ m := by
        calc
          (A - 1) * B + B = ((A - 1) + 1) * B := by
            rw [Nat.add_mul, Nat.one_mul]
          _ = A * B := by rw [Nat.sub_add_cancel hA]
          _ = 2 ^ m := hpow.symm
      have hr : r < B := by dsimp [r, B]; exact Nat.mod_lt _ h1
      have hdiv : q * B + r = u := by
        dsimp [q, B, r]
        simpa [Nat.mul_comm] using Nat.div_add_mod u (2 ^ k)
      have hradd : (B - 1 - r) + 1 + r = B := by omega
      have hsum : ((A - 1 - q) * B + (B - 1 - r)) + 1 + u = 2 ^ m := by
        calc
          ((A - 1 - q) * B + (B - 1 - r)) + 1 + u =
              ((A - 1 - q) * B + (B - 1 - r)) + 1 + (q * B + r) := by rw [hdiv]
          _ = ((A - 1 - q) * B + q * B) + ((B - 1 - r) + 1 + r) := by omega
          _ = 2 ^ m := by rw [hmul, hradd, h2m]
      have h3' : 2 ^ m - 1 - u = (A - 1 - q) * B + (B - 1 - r) := by omega
      simpa [A, B, q, r] using h3'
    rw [h3, Nat.mul_comm (2 ^ (m - k) - 1 - u / 2 ^ k) (2 ^ k),
      Nat.mul_add_div h1,
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt h1 (by decide)))]
    simp
  rw [hsub]
  have heven : 2 ∣ 2 ^ (m - k) := by
    have hmk : 1 ≤ m - k := by omega
    exact dvd_pow_self 2 (by omega)
  have hlt : u / 2 ^ k < 2 ^ (m - k) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) k), ← hpow]; exact hu
  rcases heven with ⟨q, hq⟩
  cases hpar : (u / 2 ^ k) % 2 with
  | zero =>
    have : (2 ^ (m - k) - 1 - u / 2 ^ k) % 2 = 1 := by omega
    simp [this]
  | succ r =>
    have hr : r = 0 := by have := Nat.mod_lt (u / 2 ^ k) (by norm_num : 0 < 2); omega
    subst hr
    have : (2 ^ (m - k) - 1 - u / 2 ^ k) % 2 = 0 := by omega
    simp [this]

lemma wordDisp_compl {m u t : ℕ} (hu : u < 2 ^ m) (ht : t ≤ m) :
    wordDisp m (2 ^ m - 1 - u) t = -wordDisp m u t := by
  induction t with
  | zero => simp [wordDisp]
  | succ t ih =>
    have ht' : t < m := by omega
    have ih' := ih (by omega)
    have hb := wordBit_compl hu ht'
    simp only [wordDisp, ih', hb]
    cases wordBit m u t <;> simp <;> ring

lemma wordDisp_abs_le (m u t : ℕ) : |wordDisp m u t| ≤ (t : ℤ) := by
  induction t with
  | zero => simp [wordDisp]
  | succ t ih =>
    cases hb : wordBit m u t
    · calc
        |wordDisp m u (t + 1)| = |wordDisp m u t - 1| := by
          have hrec : wordDisp m u (t + 1) = wordDisp m u t + (-1) := by
            simp [wordDisp, hb]
          rw [hrec]
          rw [sub_eq_add_neg]
        _ ≤ |wordDisp m u t| + |-1| := abs_add_le _ _
        _ = |wordDisp m u t| + 1 := by norm_num
        _ ≤ (t : ℤ) + 1 := add_le_add ih (by norm_num)
        _ = ((t + 1 : ℕ) : ℤ) := by norm_num
    · calc
        |wordDisp m u (t + 1)| = |wordDisp m u t + 1| := by simp [wordDisp, hb]
        _ ≤ |wordDisp m u t| + 1 := abs_add_le _ _
        _ ≤ (t : ℤ) + 1 := add_le_add ih (by norm_num)
        _ = ((t + 1 : ℕ) : ℤ) := by norm_num

lemma wordDisp_even_diff (m u v t : ℕ) : Even (wordDisp m v t - wordDisp m u t) := by
  induction t with
  | zero => exact ⟨0, by simp [wordDisp]⟩
  | succ t ih =>
    rcases ih with ⟨k, hk⟩
    cases hu : wordBit m u t <;> cases hv : wordBit m v t
    · refine ⟨k, ?_⟩
      simpa [wordDisp, hu, hv] using hk
    · refine ⟨k + 1, ?_⟩
      simp_all [wordDisp]
      linarith [hk]
    · refine ⟨k - 1, ?_⟩
      simp_all [wordDisp]
      linarith [hk]
    · refine ⟨k, ?_⟩
      simpa [wordDisp, hu, hv] using hk

/-- Recursive specification of the `m`-step closing-time lower bound `C_m[u, v]`
(starting from step `t + 1`). Returns the first `s ∈ {t+1..m}` with
`wordDisp m v s - wordDisp m u s = 4`, or `m + (4 - (wordDisp m v m - wordDisp m u m)) / 2`. -/
def cmatSpecAux (m u v t : ℕ) : ℕ :=
  if t < m then
    if wordDisp m v (t + 1) - wordDisp m u (t + 1) = 4 then t + 1
    else cmatSpecAux m u v (t + 1)
  else
    m + ((4 - (wordDisp m v m - wordDisp m u m)).toNat / 2)
termination_by m - t

/-- Exact `m`-step closing-time lower bound `C_m[u, v]`. -/
def cmatSpec (m u v : ℕ) : ℕ :=
  cmatSpecAux m u v 0

lemma cmatSpec_symm_rev {m i j : ℕ} (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    cmatSpec m i (2 ^ m - 1 - j) = cmatSpec m j (2 ^ m - 1 - i) := by
  suffices ∀ d t, m - t = d →
      cmatSpecAux m i (2 ^ m - 1 - j) t = cmatSpecAux m j (2 ^ m - 1 - i) t from
    this m 0 rfl
  intro d
  induction d with
  | zero =>
    intro t ht
    have hge : ¬ t < m := by omega
    unfold cmatSpecAux
    rw [ite_eq_right hge, ite_eq_right hge,
      wordDisp_compl hj le_rfl, wordDisp_compl hi le_rfl]
    congr 2; ring_nf
  | succ d ih =>
    intro t ht
    have hlt : t < m := by omega
    unfold cmatSpecAux
    rw [ite_eq_left hlt, ite_eq_left hlt,
      wordDisp_compl hj (by omega), wordDisp_compl hi (by omega)]
    have hdiff : -wordDisp m j (t + 1) - wordDisp m i (t + 1) =
        -wordDisp m i (t + 1) - wordDisp m j (t + 1) := by ring
    rw [hdiff]
    split_ifs
    · rfl
    · exact ih (t + 1) (by omega)

/-- Link between `trajGo8` and `wordDisp 8`. -/
private lemma trajGo8_spec (k idx pos : ℕ) (acc : List ℕ) (hk : k ≤ 8)
    (hpos : (pos : ℤ) = 9 + wordDisp 8 idx (8 - k)) :
    trajGo8 k idx pos acc =
      acc.reverse ++ (List.range k).map (fun j => (9 + wordDisp 8 idx (8 - k + j + 1)).toNat) := by
  induction k generalizing pos acc with
  | zero => simp [trajGo8]
  | succ k ih =>
    simp only [trajGo8, nat_add_eq, nat_sub_eq, nat_div_eq, nat_mod_eq]
    have hstep_idx : 8 - (k + 1) < 8 := by omega
    have hbit_eq : Nat.beq (idx / 2 ^ k % 2) 0 = wordBit 8 idx (8 - (k + 1)) := by
      unfold wordBit
      have hexp : 8 - 1 - (8 - (k + 1)) = k := by omega
      rw [hexp]
      cases h : decide (idx / 2 ^ k % 2 = 0)
      · rw [decide_eq_false_iff_not] at h; exact (nat_beq_eq_false _ _).mpr h
      · rw [decide_eq_true_eq] at h; exact (nat_beq_eq_true _ _).mpr h
    set pos' := if Nat.beq (idx / 2 ^ k % 2) 0 = true then pos + 1 else pos - 1
    have hpos_ge : 1 ≤ pos := by
      have habs := wordDisp_abs_le 8 idx (8 - (k + 1))
      rcases abs_le.mp habs with ⟨hlo, _⟩; omega
    have hpos' : (pos' : ℤ) = 9 + wordDisp 8 idx (8 - k) := by
      cases hbit : wordBit 8 idx (8 - (k + 1)) with
      | false =>
        have hbeq : Nat.beq (idx / 2 ^ k % 2) 0 = false := by rw [hbit_eq, hbit]
        have hcast : ((pos - 1 : ℕ) : ℤ) = (pos : ℤ) - 1 := by
          have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.sub_add_cancel hpos_ge)
          norm_num at h ⊢
          linarith
        have hdisp : wordDisp 8 idx (8 - k) = wordDisp 8 idx (8 - (k + 1)) - 1 := by
          rw [show 8 - k = (8 - (k + 1)) + 1 by omega]
          have hbit' : wordBit 8 idx (7 - k) = false := by
            simpa [show 8 - (k + 1) = 7 - k by omega] using hbit
          simp [wordDisp, hbit']
          ring
        simp [pos', hbeq]
        rw [hcast, hpos, hdisp]
        ring
      | true =>
        have hbeq : Nat.beq (idx / 2 ^ k % 2) 0 = true := by rw [hbit_eq, hbit]
        have hcast : ((pos + 1 : ℕ) : ℤ) = (pos : ℤ) + 1 := by norm_num
        have hdisp : wordDisp 8 idx (8 - k) = wordDisp 8 idx (8 - (k + 1)) + 1 := by
          rw [show 8 - k = (8 - (k + 1)) + 1 by omega]
          have hbit' : wordBit 8 idx (7 - k) = true := by
            simpa [show 8 - (k + 1) = 7 - k by omega] using hbit
          simp [wordDisp, hbit']
        simp [pos', hbeq]
        rw [hpos, hdisp]
        ring
    have hpos'_nat : pos' = (9 + wordDisp 8 idx (8 - (k + 1) + 0 + 1)).toNat := by
      have : 8 - (k + 1) + 0 + 1 = 8 - k := by omega
      rw [this, ← hpos']; exact (Int.toNat_natCast pos').symm
    change trajGo8 k idx pos' (pos' :: acc) = _
    rw [ih pos' (pos' :: acc) (by omega) hpos', List.reverse_cons, List.append_assoc,
      List.singleton_append, List.range_succ_eq_map, List.map_cons, List.map_map, hpos'_nat]
    congr 2
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_def]
    congr 3; omega

lemma trajOf8_eq (idx : ℕ) :
    trajOf8 idx = (List.range 8).map (fun j => (9 + wordDisp 8 idx (j + 1)).toNat) := by
  simpa [trajOf8, wordDisp] using trajGo8_spec 8 idx 9 [] le_rfl (by simp [wordDisp])

lemma cmatFast_eq_cmatSpec (u v : ℕ) :
    cmatFast (trajOf8 u) (trajOf8 v) = cmatSpec 8 u v := by
  have haux : ∀ (d t lastU lastV : ℕ), t ≤ 8 → 8 - t = d →
      (lastU : ℤ) = 9 + wordDisp 8 u t →
      (lastV : ℤ) = 9 + wordDisp 8 v t →
      cmatGo (t + 1) lastU lastV
        ((List.range d).map (fun j => (9 + wordDisp 8 u (t + j + 1)).toNat))
        ((List.range d).map (fun j => (9 + wordDisp 8 v (t + j + 1)).toNat)) =
      cmatSpecAux 8 u v t := by
    intro d
    induction d with
    | zero =>
      intro t lastU lastV htle ht hlu hlv
      have ht8 : t = 8 := by omega
      subst ht8
      simp only [List.range_zero, List.map_nil, cmatGo, nat_add_eq, nat_sub_eq, nat_div_eq]
      unfold cmatSpecAux
      rw [ite_eq_right (by omega)]
      congr 2
      omega
    | succ d ih =>
      intro t lastU lastV htle ht hlu hlv
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
      simp only [cmatGo, nat_add_eq, Function.comp_def]
      unfold cmatSpecAux
      have hlt : t < 8 := by omega
      rw [ite_eq_left hlt]
      have hpu_nn : 0 ≤ 9 + wordDisp 8 u (t + 1) := by
        have := (abs_le.mp (wordDisp_abs_le 8 u (t + 1))).1; omega
      have hpv_nn : 0 ≤ 9 + wordDisp 8 v (t + 1) := by
        have := (abs_le.mp (wordDisp_abs_le 8 v (t + 1))).1; omega
      have hpu_cast : (((9 + wordDisp 8 u (t + 0 + 1)).toNat : ℕ) : ℤ) =
          9 + wordDisp 8 u (t + 1) := by
        simpa [add_zero] using Int.toNat_of_nonneg hpu_nn
      have hpv_cast : (((9 + wordDisp 8 v (t + 0 + 1)).toNat : ℕ) : ℤ) =
          9 + wordDisp 8 v (t + 1) := by
        simpa [add_zero] using Int.toNat_of_nonneg hpv_nn
      by_cases hhit : wordDisp 8 v (t + 1) - wordDisp 8 u (t + 1) = 4
      · have hbeq : Nat.beq (9 + wordDisp 8 v (t + 0 + 1)).toNat
            ((9 + wordDisp 8 u (t + 0 + 1)).toNat + 4) = true :=
          (nat_beq_eq_true _ _).mpr (by omega)
        simp [hbeq, hhit]
      · have hbeq : Nat.beq (9 + wordDisp 8 v (t + 0 + 1)).toNat
            ((9 + wordDisp 8 u (t + 0 + 1)).toNat + 4) = false :=
          (nat_beq_eq_false _ _).mpr (by omega)
        simp [hbeq, hhit]
        have hm1 : List.map (fun x => (9 + wordDisp 8 u (t + (x + 1) + 1)).toNat) (List.range d) =
            List.map (fun x => (9 + wordDisp 8 u (t + 1 + x + 1)).toNat) (List.range d) :=
          List.map_congr_left fun x _ => by congr 3; omega
        have hm2 : List.map (fun x => (9 + wordDisp 8 v (t + (x + 1) + 1)).toNat) (List.range d) =
            List.map (fun x => (9 + wordDisp 8 v (t + 1 + x + 1)).toNat) (List.range d) :=
          List.map_congr_left fun x _ => by congr 3; omega
        rw [hm1, hm2]
        exact ih (t + 1) _ _ (by omega) (by omega) hpu_cast hpv_cast
  unfold cmatFast cmatSpec
  rw [trajOf8_eq, trajOf8_eq]
  simpa using haux 8 0 9 9 (by norm_num) rfl (by simp [wordDisp]) (by simp [wordDisp])

/-! ## `S₀` Shard Soundness (`128 × 128` Centrosymmetric Blocks) -/

private lemma checkRowVsS0_sound (r1 : RowData0) (qa0 qb0 : ℕ) (rows : List RowData0)
    (k0 : ℕ) (hchk : checkRowVsS0 r1 (qa0 / Q_BASE ^ k0) (qb0 / Q_BASE ^ k0) rows = true)
    (d : ℕ) (hd : d < rows.length) :
    checkPairS0 r1 (rows[d]'hd)
      ((qa0 / Q_BASE ^ (k0 + d)) % Q_BASE)
      ((qb0 / Q_BASE ^ (k0 + d)) % Q_BASE) = true := by
  induction rows generalizing k0 d with
  | nil => cases hd
  | cons r2 rest ih =>
    simp only [checkRowVsS0, nat_div_eq, nat_mod_eq] at hchk
    split at hchk
    · rename_i hpair
      cases d with
      | zero => simpa using hpair
      | succ d' =>
        have hda : qa0 / Q_BASE ^ k0 / Q_BASE = qa0 / Q_BASE ^ (k0 + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        have hdb : qb0 / Q_BASE ^ k0 / Q_BASE = qb0 / Q_BASE ^ (k0 + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        rw [hda, hdb] at hchk
        have := ih (k0 + 1) hchk d' (Nat.lt_of_succ_lt_succ hd)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · cases hchk

private lemma indexedRows0_length (s : ℕ) (ls qs : List (ℕ × ℕ)) (heq : ls.length = qs.length) :
    (indexedRows0 s ls qs).length = ls.length := by
  induction ls generalizing s qs with
  | nil => cases qs <;> simp [indexedRows0] at heq ⊢
  | cons x ls ih =>
    cases qs with
    | nil => simp at heq
    | cons y qs =>
      simp only [indexedRows0, List.length_cons]
      exact congrArg Nat.succ (ih (s + 1) qs (by simpa using heq))

private lemma indexedRows0_getElem (s : ℕ) (ls qs : List (ℕ × ℕ)) (heq : ls.length = qs.length)
    (m : ℕ) (hm : m < ls.length) :
    (indexedRows0 s ls qs)[m]'(by rw [indexedRows0_length s ls qs heq]; exact hm) =
      mkRow0 (s + m) (ls[m]'hm).1 (ls[m]'hm).2
        (qs[m]'(heq ▸ hm)).1 (qs[m]'(heq ▸ hm)).2 := by
  induction ls generalizing s qs m with
  | nil => cases hm
  | cons x ls ih =>
    cases qs with
    | nil => simp at heq
    | cons y qs =>
      cases m with
      | zero => simp [indexedRows0]
      | succ m' =>
        simp only [indexedRows0, List.getElem_cons_succ, nat_add_eq]
        rw [ih (s + 1) qs (by simpa using heq) m' (Nat.lt_of_succ_lt_succ hm)]
        congr 1; omega

private lemma checkRangeGoS0_sound (lo hi offset : ℕ) (rows : List RowData0)
    (hidx : ∀ m (hm : m < rows.length), rows[m].idx = offset + m)
    (hchk : checkRangeGoS0 lo hi rows = true)
    {a b : ℕ} (ha_lo : lo ≤ offset + a) (ha_hi : offset + a < hi)
    (hab : a ≤ b) (hb : b < rows.length) :
    checkPairS0 (rows[a]'(Nat.lt_of_le_of_lt hab hb)) (rows[b]'hb)
      (((rows[a]'(Nat.lt_of_le_of_lt hab hb)).qaRow / Q_BASE ^ (b - a)) % Q_BASE)
      (((rows[a]'(Nat.lt_of_le_of_lt hab hb)).qbRow / Q_BASE ^ (b - a)) % Q_BASE) = true := by
  induction rows generalizing offset a b with
  | nil => cases hb
  | cons r rest ih =>
    have hr_idx : r.idx = offset := by simpa using hidx 0 (Nat.zero_lt_succ _)
    have hrest_idx : ∀ m (hm : m < rest.length), rest[m].idx = (offset + 1) + m := by
      intro m hm
      have := hidx (m + 1) (Nat.succ_lt_succ hm)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    simp only [checkRangeGoS0, hr_idx] at hchk
    rw [(nat_ble_eq_false hi offset).mpr (by omega)] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases a with
    | zero =>
      rw [Nat.ble_eq.mpr (by omega)] at hchk
      simp only [↓reduceIte] at hchk
      split at hchk
      · rename_i hrow
        have hrow' : checkRowVsS0 r (r.qaRow / Q_BASE ^ 0) (r.qbRow / Q_BASE ^ 0) (r :: rest) = true := by
          simpa using hrow
        simpa using checkRowVsS0_sound r r.qaRow r.qbRow (r :: rest) 0 hrow' b hb
      · cases hchk
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have hchk_rest : checkRangeGoS0 lo hi rest = true := by
          split at hchk
          · split at hchk
            · exact hchk
            · cases hchk
          · exact hchk
        have := ih (offset + 1) hrest_idx hchk_rest
          (by omega) (by omega) (Nat.le_of_succ_le_succ hab) (Nat.lt_of_succ_lt_succ hb)
        simpa [Nat.succ_sub_succ] using this

private lemma checkRangeGoS0_indexed_sound (lo hi : ℕ)
    (ls qs : List (ℕ × ℕ)) (heq_len : ls.length = qs.length)
    (hchk : checkRangeGoS0 lo hi (indexedRows0 0 ls qs) = true)
    {a b : ℕ} (ha_lo : lo ≤ a) (ha_hi : a < hi) (hab : a ≤ b) (hb : b < ls.length) :
    let ha := Nat.lt_of_le_of_lt hab hb
    checkPairS0
      (mkRow0 a (ls[a]'ha).1 (ls[a]'ha).2 (qs[a]'(heq_len ▸ ha)).1 (qs[a]'(heq_len ▸ ha)).2)
      (mkRow0 b (ls[b]'hb).1 (ls[b]'hb).2 (qs[b]'(heq_len ▸ hb)).1 (qs[b]'(heq_len ▸ hb)).2)
      (((qs[a]'(heq_len ▸ ha)).1 / Q_BASE ^ (b - a)) % Q_BASE)
      (((qs[a]'(heq_len ▸ ha)).2 / Q_BASE ^ (b - a)) % Q_BASE) = true := by
  have ha : a < ls.length := Nat.lt_of_le_of_lt hab hb
  have hidx : ∀ m (hm : m < (indexedRows0 0 ls qs).length),
      (indexedRows0 0 ls qs)[m].idx = 0 + m := by
    intro m hm
    have hm' : m < ls.length := by rw [indexedRows0_length 0 ls qs heq_len] at hm; exact hm
    rw [indexedRows0_getElem 0 ls qs heq_len m hm']
    rfl
  have hp := checkRangeGoS0_sound lo hi 0 (indexedRows0 0 ls qs) hidx hchk
    (by omega) (by omega) hab (by rw [indexedRows0_length 0 ls qs heq_len]; exact hb)
  rw [indexedRows0_getElem 0 ls qs heq_len a ha,
      indexedRows0_getElem 0 ls qs heq_len b hb] at hp
  simp only [Nat.zero_add] at hp
  exact hp

private lemma checkPairS0_arith {gp gm sp1 sp2 sm1 sm2 qa qb : ℕ}
    (h1 : gp + gm + C0_A_ADD ≤ TWO_D * qa + M_BIAS0 * ((sp1 + sp2) + (sm1 + sm2)))
    (h2 : gp + M_BIAS0 * (sm1 + sm2) + C0_B_ADD ≤ TWO_D * qb + gm + M_BIAS0 * (sp1 + sp2)) :
    ((gp : ℤ) - (M_BIAS0 : ℤ) * ((sp1 + sp2 : ℕ) : ℤ) + (H0_DIM : ℤ) * (M_BIAS0 : ℤ) * (M_BIAS0 : ℤ)) +
      ((gm : ℤ) - (M_BIAS0 : ℤ) * ((sm1 + sm2 : ℕ) : ℤ) + (H0_DIM : ℤ) * (M_BIAS0 : ℤ) * (M_BIAS0 : ℤ)) ≤
        2 * (D_SCALE : ℤ) * ((qa : ℤ) - (Q_BIAS : ℤ)) - (P_NUM_M8 : ℤ) ∧
    ((gp : ℤ) - (M_BIAS0 : ℤ) * ((sp1 + sp2 : ℕ) : ℤ) + (H0_DIM : ℤ) * (M_BIAS0 : ℤ) * (M_BIAS0 : ℤ)) -
      ((gm : ℤ) - (M_BIAS0 : ℤ) * ((sm1 + sm2 : ℕ) : ℤ) + (H0_DIM : ℤ) * (M_BIAS0 : ℤ) * (M_BIAS0 : ℤ)) ≤
        2 * (D_SCALE : ℤ) * ((qb : ℤ) - (Q_BIAS : ℤ)) - (P_NUM_M8 : ℤ) := by
  have h1z : (gp : ℤ) + (gm : ℤ) + (C0_A_ADD : ℤ) ≤
      (TWO_D : ℤ) * (qa : ℤ) + (M_BIAS0 : ℤ) * (((sp1 : ℤ) + (sp2 : ℤ)) + ((sm1 : ℤ) + (sm2 : ℤ))) := by
    exact_mod_cast h1
  have h2z : (gp : ℤ) + (M_BIAS0 : ℤ) * ((sm1 : ℤ) + (sm2 : ℤ)) + (C0_B_ADD : ℤ) ≤
      (TWO_D : ℤ) * (qb : ℤ) + (gm : ℤ) + (M_BIAS0 : ℤ) * ((sp1 : ℤ) + (sp2 : ℤ)) := by
    exact_mod_cast h2
  have hcA : (C0_A_ADD : ℤ) =
      2 * (H0_DIM : ℤ) * (M_BIAS0 : ℤ) * (M_BIAS0 : ℤ) +
        (TWO_D : ℤ) * (Q_BIAS : ℤ) + (P_NUM_M8 : ℤ) := by
    norm_num [C0_A_ADD, H0_DIM, M_BIAS0, TWO_D, Q_BIAS, P_NUM_M8]
  have hcB : (C0_B_ADD : ℤ) = (TWO_D : ℤ) * (Q_BIAS : ℤ) + (P_NUM_M8 : ℤ) := by
    norm_num [C0_B_ADD, TWO_D, Q_BIAS, P_NUM_M8]
  have h2d : (TWO_D : ℤ) = 2 * (D_SCALE : ℤ) := by norm_num [TWO_D, D_SCALE]
  rw [hcA, h2d] at h1z
  rw [hcB, h2d] at h2z
  push_cast
  constructor
  · linarith only [h1z]
  · linarith only [h2z]

private lemma checkPairS0_sound {i j : Fin H0_DIM}
    (cp1 cm1 cp2 cm2 qa1 qb1 qa2 qb2 qa qb : ℕ)
    (hchk : checkPairS0 (mkRow0 i.1 cp1 cm1 qa1 qb1) (mkRow0 j.1 cp2 cm2 qa2 qb2) qa qb = true) :
    (∑ k : Fin H0_DIM, unpackEntryG H0_DIM M_BIAS0 C_BASE0 cp1 (i.1 + 1) k *
        unpackEntryG H0_DIM M_BIAS0 C_BASE0 cp2 (j.1 + 1) k) +
      (∑ k : Fin H0_DIM, unpackEntryG H0_DIM M_BIAS0 C_BASE0 cm1 (i.1 + 1) k *
        unpackEntryG H0_DIM M_BIAS0 C_BASE0 cm2 (j.1 + 1) k) ≤
        2 * (D_SCALE : ℤ) * ((qa : ℤ) - (Q_BIAS : ℤ)) - (P_NUM_M8 : ℤ) ∧
    (∑ k : Fin H0_DIM, unpackEntryG H0_DIM M_BIAS0 C_BASE0 cp1 (i.1 + 1) k *
        unpackEntryG H0_DIM M_BIAS0 C_BASE0 cp2 (j.1 + 1) k) -
      (∑ k : Fin H0_DIM, unpackEntryG H0_DIM M_BIAS0 C_BASE0 cm1 (i.1 + 1) k *
        unpackEntryG H0_DIM M_BIAS0 C_BASE0 cm2 (j.1 + 1) k) ≤
        2 * (D_SCALE : ℤ) * ((qb : ℤ) - (Q_BIAS : ℤ)) - (P_NUM_M8 : ℤ) := by
  have hparam : H0_DIM * C_BASE0 * C_BASE0 < R_BASE0 := by
    norm_num [H0_DIM, C_BASE0, R_BASE0]
  have hmb : M_BIAS0 < C_BASE0 := by norm_num [M_BIAS0, C_BASE0]
  have hdotP := signed_dot_from_kdotG (by decide : 1 ≤ H0_DIM) hmb hparam
    cp1 (i.1 + 1) cp2 (j.1 + 1)
    (by have := i.2; dsimp [H0_DIM] at *; omega)
    (by have := j.2; dsimp [H0_DIM] at *; omega)
  have hdotM := signed_dot_from_kdotG (by decide : 1 ≤ H0_DIM) hmb hparam
    cm1 (i.1 + 1) cm2 (j.1 + 1)
    (by have := i.2; dsimp [H0_DIM] at *; omega)
    (by have := j.2; dsimp [H0_DIM] at *; omega)
  simp only [checkPairS0, Bool.and_eq_true, Nat.ble_eq, nat_add_eq, nat_mul_eq] at hchk
  rcases hchk with ⟨h1, h2⟩
  rw [hdotP, hdotM]
  exact checkPairS0_arith h1 h2

theorem checkRangeGoS0_allRows_sound (lo hi : ℕ)
    (hchk : checkRangeGoS0 lo hi allRows0 = true)
    {i j : Fin H0_DIM} (hi_lo : lo ≤ i.1) (hi_hi : i.1 < hi) (hij : i.1 ≤ j.1) :
    (∑ k : Fin H0_DIM, lowerCertL0p i k * lowerCertL0p j k) +
      (∑ k : Fin H0_DIM, lowerCertL0m i k * lowerCertL0m j k) ≤
        2 * (D_SCALE : ℤ) * qIntM8
          ⟨i.1, by have hi := i.2; norm_num [H0_DIM] at hi; omega⟩
          ⟨j.1, by have hj := j.2; norm_num [H0_DIM] at hj; omega⟩ - (P_NUM_M8 : ℤ) ∧
    (∑ k : Fin H0_DIM, lowerCertL0p i k * lowerCertL0p j k) -
      (∑ k : Fin H0_DIM, lowerCertL0m i k * lowerCertL0m j k) ≤
        2 * (D_SCALE : ℤ) * qIntM8
          ⟨i.1, by have hi := i.2; norm_num [H0_DIM] at hi; omega⟩
          ⟨255 - j.1, by have hj := j.2; norm_num [H0_DIM] at hj; omega⟩ - (P_NUM_M8 : ℤ) := by
  have heq_len : l0CompactData.length = qUpperData.length := by
    rw [l0CompactData_length, qUpperData_length]
  have hi_lt : i.1 < l0CompactData.length := by rw [l0CompactData_length]; exact i.2
  have hj_lt : j.1 < l0CompactData.length := by rw [l0CompactData_length]; exact j.2
  have hp := checkRangeGoS0_indexed_sound lo hi l0CompactData qUpperData heq_len hchk
    hi_lo hi_hi hij hj_lt
  have hdi_l : l0CompactData.getD i.1 (0, 0) = l0CompactData[i.1] := by
    simp [List.getD_eq_getElem?_getD, hi_lt]
  have hdj_l : l0CompactData.getD j.1 (0, 0) = l0CompactData[j.1] := by
    simp [List.getD_eq_getElem?_getD, hj_lt]
  have hdi_q : qUpperData.getD i.1 (0, 0) = qUpperData[i.1]'(heq_len ▸ hi_lt) := by
    simp [List.getD_eq_getElem?_getD, heq_len ▸ hi_lt]
  have hqa_eq : qB256 i.1 j.1 = ((qUpperData[i.1]'(heq_len ▸ hi_lt)).1 / Q_BASE ^ (j.1 - i.1)) % Q_BASE := by
    have hi128 : i.1 < 128 := i.2
    have hj128 : j.1 < 128 := j.2
    simp only [qB256, hi128, hj128, ite_true, qBA_of_le hij, hdi_q]
  have hqb_eq : qB256 i.1 (255 - j.1) =
      ((qUpperData[i.1]'(heq_len ▸ hi_lt)).2 / Q_BASE ^ (j.1 - i.1)) % Q_BASE := by
    have hi128 : i.1 < 128 := i.2
    have hj128 : j.1 < 128 := j.2
    have hnot : ¬ (255 - j.1 < 128) := by omega
    simp only [qB256, hi128, hnot, ite_true, ite_false, nat_sub_eq,
      show 255 - (255 - j.1) = j.1 by omega, qBB_of_le hij, hdi_q]
  simp only [lowerCertL0p, lowerCertL0m, hdi_l, hdj_l, qIntM8, Int.ofNat_eq_natCast, hqa_eq, hqb_eq]
  exact checkPairS0_sound _ _ _ _ _ _ _ _ _ _ hp

/-! ## `S₁` Shard Soundness (`256 × 256` Centrosymmetric Blocks) -/

private lemma checkRowVsS1_sound (r1 : RowData1) (qha0 qhb0 : ℕ) (rows : List RowData1)
    (j0 iHalf : ℕ) (hiHalf : iHalf ≤ j0 / 2)
    (hidx : ∀ m (hm : m < rows.length), rows[m].idx = j0 + m)
    (hchk : checkRowVsS1 r1 (qha0 / Q_BASE ^ (j0 / 2 - iHalf))
        (qhb0 / Q_BASE ^ (j0 / 2 - iHalf)) rows = true)
    (d : ℕ) (hd : d < rows.length) :
    checkPairS1 r1 (rows[d]'hd)
      ((qha0 / Q_BASE ^ ((j0 + d) / 2 - iHalf)) % Q_BASE)
      ((qhb0 / Q_BASE ^ ((j0 + d) / 2 - iHalf)) % Q_BASE) = true := by
  induction rows generalizing j0 d with
  | nil => cases hd
  | cons r2 rest ih =>
    have hr2_idx : r2.idx = j0 := by simpa using hidx 0 (Nat.zero_lt_succ _)
    have hrest_idx : ∀ m (hm : m < rest.length), rest[m].idx = (j0 + 1) + m := by
      intro m hm
      have := hidx (m + 1) (Nat.succ_lt_succ hm)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    simp only [checkRowVsS1, hr2_idx, nat_div_eq, nat_mod_eq] at hchk
    split at hchk
    · rename_i hpair
      cases d with
      | zero => simpa using hpair
      | succ d' =>
        have hstep_div :
            (if Nat.beq (j0 % 2) 1 = true then qha0 / Q_BASE ^ (j0 / 2 - iHalf) / Q_BASE
             else qha0 / Q_BASE ^ (j0 / 2 - iHalf)) =
            qha0 / Q_BASE ^ ((j0 + 1) / 2 - iHalf) ∧
            (if Nat.beq (j0 % 2) 1 = true then qhb0 / Q_BASE ^ (j0 / 2 - iHalf) / Q_BASE
             else qhb0 / Q_BASE ^ (j0 / 2 - iHalf)) =
            qhb0 / Q_BASE ^ ((j0 + 1) / 2 - iHalf) := by
          by_cases hodd : j0 % 2 = 1
          · simp only [(nat_beq_eq_true _ _).mpr hodd, ↓reduceIte,
              Nat.div_div_eq_div_mul, ← pow_succ,
              show j0 / 2 - iHalf + 1 = (j0 + 1) / 2 - iHalf by omega, and_self]
          · simp only [(nat_beq_eq_false _ _).mpr hodd, Bool.false_eq_true, ↓reduceIte,
              show j0 / 2 - iHalf = (j0 + 1) / 2 - iHalf by omega, and_self]
        have hchk' : checkRowVsS1 r1 (qha0 / Q_BASE ^ ((j0 + 1) / 2 - iHalf))
            (qhb0 / Q_BASE ^ ((j0 + 1) / 2 - iHalf)) rest = true := by
          split at hchk
          · rename_i heq
            rw [← hstep_div.1, ← hstep_div.2, ite_eq_left heq, ite_eq_left heq]; exact hchk
          · rename_i hne
            rw [← hstep_div.1, ← hstep_div.2, ite_eq_right hne, ite_eq_right hne]; exact hchk
        have := ih (j0 + 1) (by omega) hrest_idx hchk' d' (Nat.lt_of_succ_lt_succ hd)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · cases hchk

private lemma indexedRows1_length (s : ℕ) (xs : List (ℕ × ℕ)) :
    (indexedRows1 s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih => simp [indexedRows1, ih]

private lemma indexedRows1_getElem (s : ℕ) (xs : List (ℕ × ℕ)) (m : ℕ) (hm : m < xs.length) :
    (indexedRows1 s xs)[m]'(by rw [indexedRows1_length]; exact hm) =
      mkRow1 (s + m) (xs[m]'hm).1 (xs[m]'hm).2 := by
  induction xs generalizing s m with
  | nil => cases hm
  | cons _ _ ih =>
    cases m with
    | zero => simp [indexedRows1]
    | succ m' =>
      simp only [indexedRows1, List.getElem_cons_succ, nat_add_eq]
      rw [ih (s + 1) m' (Nat.lt_of_succ_lt_succ hm)]
      congr 1; omega

private lemma checkRangeGoS1_sound (lo hi offset : ℕ) (rows : List RowData1)
    (hidx : ∀ m (hm : m < rows.length), rows[m].idx = offset + m)
    (hchk : checkRangeGoS1 lo hi rows = true)
    {a b : ℕ} (ha_lo : lo ≤ offset + a) (ha_hi : offset + a < hi)
    (hab : a ≤ b) (hb : b < rows.length) :
    let qPair := qUpperData.getD ((offset + a) / 2) (0, 0)
    checkPairS1 (rows[a]'(Nat.lt_of_le_of_lt hab hb)) (rows[b]'hb)
      ((qPair.1 / Q_BASE ^ ((offset + b) / 2 - (offset + a) / 2)) % Q_BASE)
      ((qPair.2 / Q_BASE ^ ((offset + b) / 2 - (offset + a) / 2)) % Q_BASE) = true := by
  induction rows generalizing offset a b with
  | nil => cases hb
  | cons r rest ih =>
    have hr_idx : r.idx = offset := by simpa using hidx 0 (Nat.zero_lt_succ _)
    have hrest_idx : ∀ m (hm : m < rest.length), rest[m].idx = (offset + 1) + m := by
      intro m hm
      have := hidx (m + 1) (Nat.succ_lt_succ hm)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    simp only [checkRangeGoS1, hr_idx, nat_div_eq] at hchk
    rw [(nat_ble_eq_false hi offset).mpr (by omega)] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases a with
    | zero =>
      rw [Nat.ble_eq.mpr (by omega)] at hchk
      simp only [↓reduceIte] at hchk
      split at hchk
      · rename_i hrow
        set qP := qUpperData.getD (offset / 2) (0, 0)
        have hrow' : checkRowVsS1 r (qP.1 / Q_BASE ^ (offset / 2 - offset / 2))
            (qP.2 / Q_BASE ^ (offset / 2 - offset / 2)) (r :: rest) = true := by
          simpa only [Nat.sub_self, pow_zero, Nat.div_one] using hrow
        exact checkRowVsS1_sound r qP.1 qP.2 (r :: rest) offset (offset / 2) le_rfl
          hidx hrow' b hb
      · cases hchk
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have hchk_rest : checkRangeGoS1 lo hi rest = true := by
          split at hchk
          · split at hchk
            · exact hchk
            · cases hchk
          · exact hchk
        have := ih (offset + 1) hrest_idx hchk_rest
          (by omega) (by omega) (Nat.le_of_succ_le_succ hab) (Nat.lt_of_succ_lt_succ hb)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private lemma checkRangeGoS1_indexed_sound (lo hi : ℕ)
    (ls : List (ℕ × ℕ))
    (hchk : checkRangeGoS1 lo hi (indexedRows1 0 ls) = true)
    {a b : ℕ} (ha_lo : lo ≤ a) (ha_hi : a < hi) (hab : a ≤ b) (hb : b < ls.length) :
    let ha := Nat.lt_of_le_of_lt hab hb
    let qPair := qUpperData.getD (a / 2) (0, 0)
    checkPairS1
      (mkRow1 a (ls[a]'ha).1 (ls[a]'ha).2)
      (mkRow1 b (ls[b]'hb).1 (ls[b]'hb).2)
      ((qPair.1 / Q_BASE ^ (b / 2 - a / 2)) % Q_BASE)
      ((qPair.2 / Q_BASE ^ (b / 2 - a / 2)) % Q_BASE) = true := by
  have ha : a < ls.length := Nat.lt_of_le_of_lt hab hb
  have hidx : ∀ m (hm : m < (indexedRows1 0 ls).length),
      (indexedRows1 0 ls)[m].idx = 0 + m := by
    intro m hm
    have hm' : m < ls.length := by rw [indexedRows1_length] at hm; exact hm
    rw [indexedRows1_getElem 0 ls m hm']
    rfl
  have hp := checkRangeGoS1_sound lo hi 0 (indexedRows1 0 ls) hidx hchk
    (by omega) (by omega) hab (by rw [indexedRows1_length]; exact hb)
  rw [indexedRows1_getElem 0 ls a ha,
      indexedRows1_getElem 0 ls b hb] at hp
  simpa only [Nat.zero_add] using hp

private lemma checkPairS1_arith {gp gm sp1 sp2 sm1 sm2 qha qhb qij cval : ℕ}
    (h1 : gp + gm + C1_A_ADD + TWO_D * qha ≤
      Q_DEN_M8 + TWO_D * qij + M_BIAS1 * ((sp1 + sp2) + (sm1 + sm2)))
    (h2 : gp + M_BIAS1 * (sm1 + sm2) + TWO_D * qhb ≤
      C1_B_RHS_ADD + D_SQ * cval + gm + M_BIAS1 * (sp1 + sp2)) :
    ((gp : ℤ) - (M_BIAS1 : ℤ) * ((sp1 + sp2 : ℕ) : ℤ) + (H1_DIM : ℤ) * (M_BIAS1 : ℤ) * (M_BIAS1 : ℤ)) +
      ((gm : ℤ) - (M_BIAS1 : ℤ) * ((sm1 + sm2 : ℕ) : ℤ) + (H1_DIM : ℤ) * (M_BIAS1 : ℤ) * (M_BIAS1 : ℤ)) ≤
        (Q_DEN_M8 : ℤ) - 2 * (D_SCALE : ℤ) * (((qha : ℤ) - (Q_BIAS : ℤ)) - ((qij : ℤ) - (Q_BIAS : ℤ))) ∧
    ((gp : ℤ) - (M_BIAS1 : ℤ) * ((sp1 + sp2 : ℕ) : ℤ) + (H1_DIM : ℤ) * (M_BIAS1 : ℤ) * (M_BIAS1 : ℤ)) -
      ((gm : ℤ) - (M_BIAS1 : ℤ) * ((sm1 + sm2 : ℕ) : ℤ) + (H1_DIM : ℤ) * (M_BIAS1 : ℤ) * (M_BIAS1 : ℤ)) ≤
        (Q_DEN_M8 : ℤ) + (D_SQ : ℤ) * (cval : ℤ) - 2 * (D_SCALE : ℤ) * ((qhb : ℤ) - (Q_BIAS : ℤ)) := by
  have h1z : (gp : ℤ) + (gm : ℤ) + (C1_A_ADD : ℤ) + (TWO_D : ℤ) * (qha : ℤ) ≤
      (Q_DEN_M8 : ℤ) + (TWO_D : ℤ) * (qij : ℤ) +
        (M_BIAS1 : ℤ) * (((sp1 : ℤ) + (sp2 : ℤ)) + ((sm1 : ℤ) + (sm2 : ℤ))) := by
    exact_mod_cast h1
  have h2z : (gp : ℤ) + (M_BIAS1 : ℤ) * ((sm1 : ℤ) + (sm2 : ℤ)) + (TWO_D : ℤ) * (qhb : ℤ) ≤
      (C1_B_RHS_ADD : ℤ) + (D_SQ : ℤ) * (cval : ℤ) + (gm : ℤ) +
        (M_BIAS1 : ℤ) * ((sp1 : ℤ) + (sp2 : ℤ)) := by
    exact_mod_cast h2
  have hcA : (C1_A_ADD : ℤ) = 2 * (H1_DIM : ℤ) * (M_BIAS1 : ℤ) * (M_BIAS1 : ℤ) := by
    norm_num [C1_A_ADD, H1_DIM, M_BIAS1]
  have hcB : (C1_B_RHS_ADD : ℤ) = (Q_DEN_M8 : ℤ) + (TWO_D : ℤ) * (Q_BIAS : ℤ) := by
    norm_num [C1_B_RHS_ADD, Q_DEN_M8, TWO_D, Q_BIAS]
  have h2d : (TWO_D : ℤ) = 2 * (D_SCALE : ℤ) := by norm_num [TWO_D, D_SCALE]
  rw [hcA, h2d] at h1z
  rw [hcB, h2d] at h2z
  push_cast
  constructor
  · linarith only [h1z]
  · linarith only [h2z]

private lemma checkPairS1_sound {i j : Fin H1_DIM}
    (cp1 cm1 cp2 cm2 qha qhb : ℕ)
    (hchk : checkPairS1 (mkRow1 i.1 cp1 cm1) (mkRow1 j.1 cp2 cm2) qha qhb = true) :
    (∑ k : Fin H1_DIM, unpackEntryG H1_DIM M_BIAS1 C_BASE1 cp1 (i.1 + 1) k *
        unpackEntryG H1_DIM M_BIAS1 C_BASE1 cp2 (j.1 + 1) k) +
      (∑ k : Fin H1_DIM, unpackEntryG H1_DIM M_BIAS1 C_BASE1 cm1 (i.1 + 1) k *
        unpackEntryG H1_DIM M_BIAS1 C_BASE1 cm2 (j.1 + 1) k) ≤
        (Q_DEN_M8 : ℤ) - 2 * (D_SCALE : ℤ) *
          (((qha : ℤ) - (Q_BIAS : ℤ)) - ((qB256 i.1 j.1 : ℤ) - (Q_BIAS : ℤ))) ∧
    (∑ k : Fin H1_DIM, unpackEntryG H1_DIM M_BIAS1 C_BASE1 cp1 (i.1 + 1) k *
        unpackEntryG H1_DIM M_BIAS1 C_BASE1 cp2 (j.1 + 1) k) -
      (∑ k : Fin H1_DIM, unpackEntryG H1_DIM M_BIAS1 C_BASE1 cm1 (i.1 + 1) k *
        unpackEntryG H1_DIM M_BIAS1 C_BASE1 cm2 (j.1 + 1) k) ≤
        (Q_DEN_M8 : ℤ) + (D_SQ : ℤ) * (cmatSpec 8 i.1 (255 - j.1) : ℤ) -
          2 * (D_SCALE : ℤ) * ((qhb : ℤ) - (Q_BIAS : ℤ)) := by
  have hparam : H1_DIM * C_BASE1 * C_BASE1 < R_BASE1 := by
    norm_num [H1_DIM, C_BASE1, R_BASE1]
  have hmb : M_BIAS1 < C_BASE1 := by norm_num [M_BIAS1, C_BASE1]
  have hdotP := signed_dot_from_kdotG (by decide : 1 ≤ H1_DIM) hmb hparam
    cp1 (i.1 + 1) cp2 (j.1 + 1)
    (by have := i.2; dsimp [H1_DIM] at *; omega)
    (by have := j.2; dsimp [H1_DIM] at *; omega)
  have hdotM := signed_dot_from_kdotG (by decide : 1 ≤ H1_DIM) hmb hparam
    cm1 (i.1 + 1) cm2 (j.1 + 1)
    (by have := i.2; dsimp [H1_DIM] at *; omega)
    (by have := j.2; dsimp [H1_DIM] at *; omega)
  simp only [checkPairS1, Bool.and_eq_true, Nat.ble_eq, nat_add_eq, nat_mul_eq] at hchk
  rcases hchk with ⟨h1, h2⟩
  have hcmat_eq : cmatFast (mkRow1 i.1 cp1 cm1).tr (mkRow1 j.1 cp2 cm2).ntr =
      cmatSpec 8 i.1 (255 - j.1) :=
    cmatFast_eq_cmatSpec i.1 (255 - j.1)
  rw [hcmat_eq] at h2
  rw [hdotP, hdotM]
  exact checkPairS1_arith h1 h2

theorem checkRangeGoS1_allRows_sound (lo hi : ℕ)
    (hchk : checkRangeGoS1 lo hi allRows1 = true)
    {i j : Fin H1_DIM} (hi_lo : lo ≤ i.1) (hi_hi : i.1 < hi) (hij : i.1 ≤ j.1) :
    (∑ k : Fin H1_DIM, lowerCertL1p i k * lowerCertL1p j k) +
      (∑ k : Fin H1_DIM, lowerCertL1m i k * lowerCertL1m j k) ≤
        (Q_DEN_M8 : ℤ) - 2 * (D_SCALE : ℤ) *
          (qIntM8
            ⟨i.1 / 2, by have hi := i.2; norm_num [H1_DIM] at hi; omega⟩
            ⟨j.1 / 2, by have hj := j.2; norm_num [H1_DIM] at hj; omega⟩ - qIntM8 i j) ∧
    (∑ k : Fin H1_DIM, lowerCertL1p i k * lowerCertL1p j k) -
      (∑ k : Fin H1_DIM, lowerCertL1m i k * lowerCertL1m j k) ≤
        (Q_DEN_M8 : ℤ) + (D_SQ : ℤ) * (cmatSpec 8 i.1 (255 - j.1) : ℤ) -
          2 * (D_SCALE : ℤ) * qIntM8
            ⟨i.1 / 2, by have hi := i.2; norm_num [H1_DIM] at hi; omega⟩
            ⟨(511 - j.1) / 2, by have hj := j.2; norm_num [H1_DIM] at hj; omega⟩ := by
  have hi_lt : i.1 < l1CompactData.length := by rw [l1CompactData_length]; exact i.2
  have hj_lt : j.1 < l1CompactData.length := by rw [l1CompactData_length]; exact j.2
  have hp := checkRangeGoS1_indexed_sound lo hi l1CompactData hchk hi_lo hi_hi hij hj_lt
  have hdi_l : l1CompactData.getD i.1 (0, 0) = l1CompactData[i.1] := by
    simp [List.getD_eq_getElem?_getD, hi_lt]
  have hdj_l : l1CompactData.getD j.1 (0, 0) = l1CompactData[j.1] := by
    simp [List.getD_eq_getElem?_getD, hj_lt]
  have hhalf_le : i.1 / 2 ≤ j.1 / 2 := Nat.div_le_div_right hij
  have hqha_eq : qB256 (i.1 / 2) (j.1 / 2) =
      ((qUpperData.getD (i.1 / 2) (0, 0)).1 / Q_BASE ^ (j.1 / 2 - i.1 / 2)) % Q_BASE := by
    have h1' : i.1 / 2 < 128 := by have := i.2; dsimp [H1_DIM] at *; omega
    have h2' : j.1 / 2 < 128 := by have := j.2; dsimp [H1_DIM] at *; omega
    simp only [qB256, h1', h2', ite_true, qBA_of_le hhalf_le]
  have hqhb_eq : qB256 (i.1 / 2) ((511 - j.1) / 2) =
      ((qUpperData.getD (i.1 / 2) (0, 0)).2 / Q_BASE ^ (j.1 / 2 - i.1 / 2)) % Q_BASE := by
    have h1' : i.1 / 2 < 128 := by have := i.2; dsimp [H1_DIM] at *; omega
    have h511 : (511 - j.1) / 2 = 255 - j.1 / 2 := by have := j.2; dsimp [H1_DIM] at *; omega
    have hnot : ¬ (255 - j.1 / 2 < 128) := by have := j.2; dsimp [H1_DIM] at *; omega
    rw [h511]
    simp only [qB256, h1', hnot, ite_true, ite_false, nat_sub_eq,
      show 255 - (255 - j.1 / 2) = j.1 / 2 by have := j.2; dsimp [H1_DIM] at *; omega,
      qBB_of_le hhalf_le]
  simp only [lowerCertL1p, lowerCertL1m, hdi_l, hdj_l, qIntM8, Int.ofNat_eq_natCast, hqha_eq, hqhb_eq]
  exact checkPairS1_sound _ _ _ _ _ _ hp

/-! ## Centrosymmetric Copositive Quadratic-Form Lemma (No Stored `N₀, N₁`) -/

private lemma sum_fin_double_split {h : ℕ} (f : Fin (2 * h) → ℝ) :
    ∑ u : Fin (2 * h), f u =
      ∑ i : Fin h, (f ⟨i.1, by omega⟩ + f ⟨2 * h - 1 - i.1, by omega⟩) := by
  rw [Finset.sum_add_distrib]
  have hlhs : ∑ u : Fin (2 * h), f u =
      ∑ u ∈ Finset.range (2 * h), (if hu : u < 2 * h then f ⟨u, hu⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun u => if hu : u < 2 * h then f ⟨u, hu⟩ else 0)]
    refine Finset.sum_congr rfl fun u _ => by simp [u.2]
  rw [hlhs]
  have hsplit_range :
      (∑ u ∈ Finset.range (2 * h), if hu : u < 2 * h then f ⟨u, hu⟩ else 0) =
      (∑ u ∈ Finset.range h, if hu : u < 2 * h then f ⟨u, hu⟩ else 0) +
      (∑ u ∈ Finset.range h, if hu : h + u < 2 * h then f ⟨h + u, hu⟩ else 0) := by
    have h2h : Finset.range (2 * h) = Finset.range (h + h) := by congr 1; omega
    rw [h2h, Finset.sum_range_add]
  rw [hsplit_range]
  congr 1
  · have hfirst : ∑ i : Fin h, f ⟨i.1, by omega⟩ =
        ∑ i ∈ Finset.range h, (if hi : i < h then f ⟨i, by omega⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < h then f ⟨i, by omega⟩ else 0)]
      refine Finset.sum_congr rfl fun i _ => by simp [i.2]
    rw [hfirst]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [hi, show i < 2 * h by omega, dite_true]
  · refine Finset.sum_bij (fun j hj => ⟨h - 1 - j, by rw [Finset.mem_range] at hj; omega⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      have hval : h - 1 - j₁ = h - 1 - j₂ := congrArg Fin.val heq
      omega
    · intro i _
      refine ⟨h - 1 - i.1, by rw [Finset.mem_range]; omega, ?_⟩
      apply Fin.ext; dsimp only; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hlt : h + j < 2 * h := by omega
      simp only [hlt, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega

/-- **Centrosymmetric Copositivity Certificate**: if `T : Fin (2*h) → Fin (2*h) → ℤ` is
centrosymmetric and its half-blocks satisfy entrywise
`L₊ L₊ᵀ + L₋ L₋ᵀ ≤ T_A` and `L₊ L₊ᵀ - L₋ L₋ᵀ ≤ T_B`, then `0 ≤ zᵀ T z` for **every**
nonnegative vector `z : Fin (2*h) → ℝ`. No slack matrix `N ≥ 0` needs to be stored. -/
theorem centrosym_quadForm_nonneg {h : ℕ}
    (T : Fin (2 * h) → Fin (2 * h) → ℤ)
    (hcs : ∀ u v : Fin (2 * h),
      T ⟨2 * h - 1 - u.1, by omega⟩ ⟨2 * h - 1 - v.1, by omega⟩ = T u v)
    (Lp Lm : Fin h → Fin h → ℤ)
    (hA : ∀ i j : Fin h,
      (∑ k : Fin h, Lp i k * Lp j k) + (∑ k : Fin h, Lm i k * Lm j k) ≤
        T ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)
    (hB : ∀ i j : Fin h,
      (∑ k : Fin h, Lp i k * Lp j k) - (∑ k : Fin h, Lm i k * Lm j k) ≤
        T ⟨i.1, by omega⟩ ⟨2 * h - 1 - j.1, by omega⟩)
    (z : Fin (2 * h) → ℝ) (hz : ∀ u, 0 ≤ z u) :
    0 ≤ ∑ u : Fin (2 * h), ∑ v : Fin (2 * h), (T u v : ℝ) * z u * z v := by
  let x : Fin h → ℝ := fun i => z ⟨i.1, by omega⟩
  let y : Fin h → ℝ := fun i => z ⟨2 * h - 1 - i.1, by omega⟩
  have hx : ∀ i, 0 ≤ x i := fun i => hz _
  have hy : ∀ i, 0 ≤ y i := fun i => hz _
  let TA : Fin h → Fin h → ℝ := fun i j => (T ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℝ)
  let TB : Fin h → Fin h → ℝ := fun i j => (T ⟨i.1, by omega⟩ ⟨2 * h - 1 - j.1, by omega⟩ : ℝ)
  have hsplit :
      (∑ u : Fin (2 * h), ∑ v : Fin (2 * h), (T u v : ℝ) * z u * z v) =
        ∑ i : Fin h, ∑ j : Fin h,
          (TA i j * (x i * x j + y i * y j) + TB i j * (x i * y j + y i * x j)) := by
    rw [sum_fin_double_split]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_fin_double_split, sum_fin_double_split, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : T ⟨2 * h - 1 - i.1, by omega⟩ ⟨2 * h - 1 - j.1, by omega⟩ =
        T ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := hcs ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    have h2 : T ⟨2 * h - 1 - i.1, by omega⟩ ⟨j.1, by omega⟩ =
        T ⟨i.1, by omega⟩ ⟨2 * h - 1 - j.1, by omega⟩ := by
      have := hcs ⟨i.1, by omega⟩ ⟨2 * h - 1 - j.1, by omega⟩
      have hjj : (⟨2 * h - 1 - (2 * h - 1 - j.1), by omega⟩ : Fin (2 * h)) =
          ⟨j.1, by omega⟩ := by
        have hjlt : j.1 < h := j.2
        apply Fin.ext
        dsimp only
        omega
      rwa [hjj] at this
    simp only [TA, TB, x, y, h1, h2]
    ring
  rw [hsplit]
  let Gp : Fin h → Fin h → ℝ := fun i j => ∑ k : Fin h, (Lp i k : ℝ) * (Lp j k : ℝ)
  let Gm : Fin h → Fin h → ℝ := fun i j => ∑ k : Fin h, (Lm i k : ℝ) * (Lm j k : ℝ)
  have hsos :
      0 ≤ ∑ i : Fin h, ∑ j : Fin h,
        ((Gp i j + Gm i j) * (x i * x j + y i * y j) +
         (Gp i j - Gm i j) * (x i * y j + y i * x j)) := by
    have hrearr :
        (∑ i : Fin h, ∑ j : Fin h,
          ((Gp i j + Gm i j) * (x i * x j + y i * y j) +
           (Gp i j - Gm i j) * (x i * y j + y i * x j))) =
        (∑ k : Fin h, (∑ i : Fin h, (Lp i k : ℝ) * (x i + y i)) ^ 2) +
        (∑ k : Fin h, (∑ i : Fin h, (Lm i k : ℝ) * (x i - y i)) ^ 2) := by
      have hsq : ∀ (L : Fin h → Fin h → ℤ) (w : Fin h → ℝ),
          ∑ k : Fin h, (∑ i : Fin h, (L i k : ℝ) * w i) ^ 2 =
            ∑ i : Fin h, ∑ j : Fin h, (∑ k : Fin h, (L i k : ℝ) * (L j k : ℝ)) * (w i * w j) := by
        intro L w
        have h1 : ∀ k : Fin h, (∑ i : Fin h, (L i k : ℝ) * w i) ^ 2 =
            ∑ i : Fin h, ∑ j : Fin h, ((L i k : ℝ) * (L j k : ℝ)) * (w i * w j) := fun k => by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
      rw [hsq Lp (fun i => x i + y i), hsq Lm (fun i => x i - y i), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp [Gp, Gm]; ring
    rw [hrearr]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans hsos (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  have hAr : Gp i j + Gm i j ≤ TA i j := by
    have := hA i j
    have hc : (((∑ k : Fin h, Lp i k * Lp j k) + (∑ k : Fin h, Lm i k * Lm j k) : ℤ) : ℝ) ≤
        (T ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℝ) := Int.cast_le.mpr this
    simpa [Gp, Gm, TA] using hc
  have hBr : Gp i j - Gm i j ≤ TB i j := by
    have := hB i j
    have hc : (((∑ k : Fin h, Lp i k * Lp j k) - (∑ k : Fin h, Lm i k * Lm j k) : ℤ) : ℝ) ≤
        (T ⟨i.1, by omega⟩ ⟨2 * h - 1 - j.1, by omega⟩ : ℝ) := Int.cast_le.mpr this
    simpa [Gp, Gm, TB] using hc
  have hxy1 : 0 ≤ x i * x j + y i * y j :=
    add_nonneg (mul_nonneg (hx i) (hx j)) (mul_nonneg (hy i) (hy j))
  have hxy2 : 0 ≤ x i * y j + y i * x j :=
    add_nonneg (mul_nonneg (hx i) (hy j)) (mul_nonneg (hy i) (hx j))
  exact add_le_add (mul_le_mul_of_nonneg_right hAr hxy1) (mul_le_mul_of_nonneg_right hBr hxy2)

end MathCS.SymmetricRendezvous
