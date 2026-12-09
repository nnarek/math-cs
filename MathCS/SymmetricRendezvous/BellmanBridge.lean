module

public import MathCS.SymmetricRendezvous.GridDomination
public import MathCS.SymmetricRendezvous.LowerCert
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Infinite-Tree Bellman Telescoping Bridge (`m = 8`)

Links the kernel-verified `m = 8` centrosymmetric Bellman certificate (`lowerCertM8_root_quadForm`,
`lowerCertM8_step_quadForm` in `LowerCert.lean`) and HDVZ grid domination
(`directedRendezvousValue_eq_gridInf` in `GridDomination.lean`) to the unconditional lower bound

`ENNReal.ofReal ((P_NUM_M8 : ℝ) / (Q_DEN_M8 : ℝ)) ≤ directedRendezvousValue`

where `P_NUM_M8 = 85002364751836433` and `Q_DEN_M8 = 20000059290125880`
(`P_NUM_M8 / Q_DEN_M8 ≈ 4.250105638126907 > 4.250105 > 4.25010489 > 17 / 4`).

## Proof outline
Given any probability measure `μ` on discrete walks `Path = ℕ → Bool` with finite directed
expected meeting time `V = (∫⁻ dirMeetingTime d(μ × μ)).toReal`:
1. Partition `Path × Path` at depth `K` into the pairwise-disjoint first-disagreement sets
   `diffAt k` (`0 ≤ k < K`) and the agreement set `agreeTo K`.
2. On `agreeTo K`, paths agree on steps `0..K-1` so `dirMeetingTime ≥ K`, giving both the
   diagonal contribution `K * ∑ w, p_{K,w}²` and the tail bound `∑ w, p_{K,w}² ≤ V / K`.
3. On each `diffAt k`, sub-partition by `(w, orientation, u, v)` at depth `k + 1 + m`, where
   `dirMeetingTime ≥ (k + 1) + cmatSpec m u v / 2`.
4. By the elementary tree telescoping identity
   `∑_{k<K} ∑_w p_{k,w}² = ∑_{k<K} ∑_w 2(k+1) p_{2w} p_{2w+1} + K ∑_w p_{K,w}²`,
   the sum of the Bellman closing-cost quadratic forms over `0 ≤ k < K` is at most `V`.
5. Applying `lowerCertM8_root_quadForm` at depth `0` and telescoping `lowerCertM8_step_quadForm`
   over `k = 0, ..., K - 1` yields
   `P_NUM_M8 ≤ Q_DEN_M8 * V + 2 * D_SCALE * Q_max * (V / K)` for every `K ≥ 1`.
6. Letting `K → ∞` (Archimedean property of `ℝ`) yields `P_NUM_M8 ≤ Q_DEN_M8 * V`.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal NNReal BigOperators
open MeasureTheory

namespace MathCS.SymmetricRendezvous

section PrefixCylinders

/-- MSB-first binary encoding of the first `k` steps of `p : Path`, with
`true (+1) ↦ 0` and `false (-1) ↦ 1`, matching `wordBit`. -/
def prefixCode : (k : ℕ) → Path → Fin (2 ^ k)
  | 0, _ => ⟨0, by norm_num⟩
  | k + 1, p =>
      ⟨2 * (prefixCode k p).1 + (if p k then 0 else 1), by
        have hk := (prefixCode k p).2
        rw [pow_succ]
        split_ifs <;> omega⟩

/-- Cylinder set of walks whose first `k` steps have code `w : Fin (2 ^ k)`. -/
def cyl (k : ℕ) (w : Fin (2 ^ k)) : Set Path :=
  { p : Path | prefixCode k p = w }

lemma prefixCode_div_two (k : ℕ) (p : Path) :
    (prefixCode (k + 1) p).1 / 2 = (prefixCode k p).1 := by
  simp only [prefixCode]
  cases p k <;> simp <;> omega

lemma prefixCode_mod_two (k : ℕ) (p : Path) :
    (prefixCode (k + 1) p).1 % 2 = if p k then 0 else 1 := by
  simp only [prefixCode]
  cases p k <;> simp <;> omega

lemma prefixCode_div_pow (k m : ℕ) (p : Path) :
    (prefixCode (k + m) p).1 / 2 ^ m = (prefixCode k p).1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ 2 m, mul_comm (2 ^ m) 2, ← Nat.div_div_eq_div_mul,
      show (prefixCode (k + (m + 1)) p).1 / 2 = (prefixCode (k + m) p).1 from
        prefixCode_div_two (k + m) p, ih]

lemma wordBit_prefixCode_mod (k m : ℕ) (p : Path) {t : ℕ} (ht : t < m) :
    wordBit m ((prefixCode (k + m) p).1 % 2 ^ m) t = p (k + t) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hmod_step :
        (prefixCode (k + (m + 1)) p).1 % 2 ^ (m + 1) =
          2 * ((prefixCode (k + m) p).1 % 2 ^ m) + (if p (k + m) then 0 else 1) := by
      rw [show k + (m + 1) = (k + m) + 1 by omega]
      simp only [prefixCode]
      set q := (prefixCode (k + m) p).1
      set b := if p (k + m) then 0 else 1
      have hb : b < 2 := by dsimp [b]; split_ifs <;> omega
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      have hdiv := Nat.div_add_mod q (2 ^ m)
      have hlt : 2 * (q % 2 ^ m) + b < 2 * 2 ^ m := by
        have := Nat.mod_lt q (Nat.pos_of_ne_zero (by positivity : 2 ^ m ≠ 0))
        omega
      calc (2 * q + b) % 2 ^ (m + 1)
          = (2 * (2 ^ m * (q / 2 ^ m) + q % 2 ^ m) + b) % (2 * 2 ^ m) := by rw [hdiv, hpow]
        _ = (2 * 2 ^ m * (q / 2 ^ m) + (2 * (q % 2 ^ m) + b)) % (2 * 2 ^ m) := by ring_nf
        _ = (2 * (q % 2 ^ m) + b) % (2 * 2 ^ m) := by
            rw [Nat.mul_add_mod_self_left]
        _ = 2 * (q % 2 ^ m) + b := Nat.mod_eq_of_lt hlt
    rw [wordBit, hmod_step]
    by_cases htm : t = m
    · subst htm
      have h0 : t + 1 - 1 - t = 0 := by omega
      rw [h0, pow_zero, Nat.div_one]
      cases hpk : p (k + t) <;> simp
    · have ht' : t < m := by omega
      have hsh : m + 1 - 1 - t = (m - 1 - t) + 1 := by omega
      rw [hsh, pow_succ, mul_comm (2 ^ (m - 1 - t)) 2, ← Nat.div_div_eq_div_mul]
      have hdiv2 : (2 * ((prefixCode (k + m) p).1 % 2 ^ m) +
          (if p (k + m) then 0 else 1)) / 2 = (prefixCode (k + m) p).1 % 2 ^ m := by
        cases p (k + m) <;> simp <;> omega
      rw [hdiv2]
      exact ih ht'

lemma wordDisp_prefixCode_mod (k m : ℕ) (p : Path) {s : ℕ} (hs : s ≤ m) :
    wordDisp m ((prefixCode (k + m) p).1 % 2 ^ m) s = disp p (k + s) - disp p k := by
  induction s with
  | zero => simp [wordDisp, disp]
  | succ s ih =>
    rw [show k + (s + 1) = (k + s) + 1 by omega, wordDisp, disp,
      ih (by omega), wordBit_prefixCode_mod k m p (by omega)]
    cases p (k + s) <;> simp [stepVal] <;> omega

lemma prefixCode_eq_imp_step_eq {k : ℕ} {x y : Path}
    (h : prefixCode k x = prefixCode k y) {t : ℕ} (ht : t < k) : x t = y t := by
  have hx := wordBit_prefixCode_mod 0 k x ht
  have hy := wordBit_prefixCode_mod 0 k y ht
  simp only [Nat.zero_add] at hx hy
  have hval : ∀ n, n = k → (prefixCode n x).1 = (prefixCode n y).1 := by
    rintro _ rfl; exact congrArg Fin.val h
  rw [← hx, ← hy, hval (0 + k) (Nat.zero_add k)]

lemma prefixCode_eq_imp_disp_eq {k : ℕ} {x y : Path}
    (h : prefixCode k x = prefixCode k y) {t : ℕ} (ht : t ≤ k) : disp x t = disp y t := by
  induction t with
  | zero => simp [disp]
  | succ t ih =>
    rw [disp, disp, ih (by omega), prefixCode_eq_imp_step_eq h (by omega)]

lemma measurableSet_cyl (k : ℕ) (w : Fin (2 ^ k)) : MeasurableSet (cyl k w) := by
  induction k with
  | zero =>
    have hw : w = ⟨0, by norm_num⟩ := by ext; have := w.2; simp at this; omega
    have huniv : cyl 0 w = Set.univ := by
      ext p; simp [cyl, prefixCode, hw]
    rw [huniv]; exact MeasurableSet.univ
  | succ k ih =>
    have hw2 : w.1 / 2 < 2 ^ k := by
      have hw' : w.1 < 2 ^ k * 2 := lt_of_lt_of_eq w.2 (pow_succ 2 k)
      omega
    have heq : cyl (k + 1) w =
        cyl k ⟨w.1 / 2, hw2⟩ ∩ { p : Path | p k = (w.1 % 2 == 0) } := by
      ext p
      simp only [cyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.ext_iff]
      constructor
      · intro h
        constructor
        · rw [← prefixCode_div_two k p, h]
        · have hm := prefixCode_mod_two k p
          rw [h] at hm
          cases hpk : p k <;> simp_all
      · rintro ⟨hd, hb⟩
        simp only [prefixCode]
        have hdm := Nat.div_add_mod w.1 2
        rw [hd]
        cases hpk : p k
        · rw [hpk] at hb
          have hmod : w.1 % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one w.1 with h0 | h1
            · simp [h0] at hb
            · exact h1
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · rw [hpk] at hb
          have hmod : w.1 % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one w.1 with h0 | h1
            · exact h0
            · simp [h1] at hb
          simp only [↓reduceIte]; omega
    rw [heq]
    exact (ih ⟨w.1 / 2, hw2⟩).inter ((measurable_pi_apply k) (measurableSet_singleton _))

lemma cyl_disjoint {k : ℕ} {w₁ w₂ : Fin (2 ^ k)} (h : w₁ ≠ w₂) :
    Disjoint (cyl k w₁) (cyl k w₂) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  exact h (hp1.symm.trans hp2)

lemma cyl_split (k : ℕ) (w : Fin (2 ^ k)) :
    cyl k w =
      cyl (k + 1) ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩ ∪
      cyl (k + 1) ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩ := by
  ext p
  simp only [cyl, Set.mem_union, Set.mem_setOf_eq, Fin.ext_iff, prefixCode]
  cases p k <;> simp <;> omega

/-- Cylinder probability `p_{k, w} = (μ (cyl k w)).toReal`. -/
noncomputable def cylProb (μ : Measure Path) (k : ℕ) (w : Fin (2 ^ k)) : ℝ :=
  (μ (cyl k w)).toReal

lemma cylProb_nonneg (μ : Measure Path) (k : ℕ) (w : Fin (2 ^ k)) :
    0 ≤ cylProb μ k w := ENNReal.toReal_nonneg

lemma cylProb_split (μ : Measure Path) [IsProbabilityMeasure μ] (k : ℕ) (w : Fin (2 ^ k)) :
    cylProb μ k w =
      cylProb μ (k + 1) ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩ +
      cylProb μ (k + 1) ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩ := by
  unfold cylProb
  rw [cyl_split k w, measure_union]
  · exact ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)
  · exact cyl_disjoint (by intro h; have := congrArg Fin.val h; simp at this)
  · exact measurableSet_cyl _ _

lemma cylProb_zero (μ : Measure Path) [IsProbabilityMeasure μ] :
    cylProb μ 0 ⟨0, by norm_num⟩ = 1 := by
  have huniv : cyl 0 ⟨0, by norm_num⟩ = Set.univ := by
    ext p; simp [cyl, prefixCode]
  rw [cylProb, huniv, measure_univ]
  simp

private lemma sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℝ) :
    ∑ a : Fin (2 * n), f a =
      ∑ u : Fin n, (f ⟨2 * u.1, by omega⟩ + f ⟨2 * u.1 + 1, by omega⟩) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ a : Fin (2 * (n + 1)), f a =
        (∑ a : Fin (2 * n), f ⟨a.1, by omega⟩) +
          (f ⟨2 * n, by omega⟩ + f ⟨2 * n + 1, by omega⟩) := by
      let g : Fin (2 * n + 1 + 1) → ℝ := fun a => f ⟨a.1, by omega⟩
      have heq : ∑ a : Fin (2 * (n + 1)), f a = ∑ a : Fin (2 * n + 1 + 1), g a :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
      rw [heq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
      rfl
    rw [hsplit, Fin.sum_univ_castSucc, ih (fun a => f ⟨a.1, by omega⟩)]
    rfl

private lemma sum_fin_pow_succ {k : ℕ} (f : Fin (2 ^ (k + 1)) → ℝ) :
    ∑ a : Fin (2 ^ (k + 1)), f a =
      ∑ u : Fin (2 ^ k),
        (f ⟨2 * u.1, by rw [pow_succ]; omega⟩ +
         f ⟨2 * u.1 + 1, by rw [pow_succ]; omega⟩) := by
  let g : Fin (2 * 2 ^ k) → ℝ := fun a => f ⟨a.1, by rw [pow_succ]; omega⟩
  have h1 : ∑ a : Fin (2 ^ (k + 1)), f a = ∑ a : Fin (2 * 2 ^ k), g a := by
    refine Fintype.sum_equiv (finCongr (by rw [pow_succ, mul_comm])) _ _ fun a => rfl
  rw [h1, sum_fin_two_mul g]

private lemma sum_fin_pow_succ_blocks {k : ℕ} (f : Fin (2 ^ (k + 1)) → ℝ) :
    ∑ a : Fin (2 ^ (k + 1)), f a =
      (∑ u : Fin (2 ^ k), f ⟨u.1, by rw [pow_succ]; omega⟩) +
      (∑ v : Fin (2 ^ k), f ⟨2 ^ k + v.1, by rw [pow_succ]; omega⟩) := by
  let g : Fin (2 ^ k + 2 ^ k) → ℝ := fun a => f ⟨a.1, by rw [pow_succ]; omega⟩
  have h1 : ∑ a : Fin (2 ^ (k + 1)), f a = ∑ a : Fin (2 ^ k + 2 ^ k), g a := by
    refine Fintype.sum_equiv (finCongr (by rw [pow_succ]; ring)) _ _ fun a => rfl
  rw [h1, Fin.sum_univ_add]
  rfl

lemma mul_pow_add_lt {k m : ℕ} (w : Fin (2 ^ k)) (u : Fin (2 ^ m)) :
    w.1 * 2 ^ m + u.1 < 2 ^ (k + m) := by
  rw [pow_add]
  have hw : w.1 + 1 ≤ 2 ^ k := w.2
  have hu : u.1 < 2 ^ m := u.2
  nlinarith

lemma mul_pow_succ_add_lt {k m : ℕ} (w : Fin (2 ^ k)) (u : Fin (2 ^ m)) :
    w.1 * 2 ^ (m + 1) + u.1 < 2 ^ (k + 1 + m) := by
  have hlen : 2 ^ (k + 1 + m) = 2 ^ k * 2 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
  rw [hlen]
  have hw : w.1 + 1 ≤ 2 ^ k := w.2
  have hu : u.1 < 2 ^ (m + 1) := lt_of_lt_of_le u.2 (Nat.pow_le_pow_right (by omega) (by omega))
  nlinarith

lemma mul_pow_succ_add_half_lt {k m : ℕ} (w : Fin (2 ^ k)) (v : Fin (2 ^ m)) :
    w.1 * 2 ^ (m + 1) + 2 ^ m + v.1 < 2 ^ (k + 1 + m) := by
  have hlen : 2 ^ (k + 1 + m) = 2 ^ k * 2 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
  rw [hlen]
  have hw : w.1 + 1 ≤ 2 ^ k := w.2
  have hv : 2 ^ m + v.1 < 2 ^ (m + 1) := by rw [pow_succ]; have := v.2; omega
  have hmul : (w.1 + 1) * 2 ^ (m + 1) ≤ 2 ^ k * 2 ^ (m + 1) := Nat.mul_le_mul_right _ hw
  linarith

lemma cylProb_sum_ext (μ : Measure Path) [IsProbabilityMeasure μ]
    (k m : ℕ) (w : Fin (2 ^ k)) :
    ∑ u : Fin (2 ^ m),
        cylProb μ (k + m) ⟨w.1 * 2 ^ m + u.1, mul_pow_add_lt w u⟩ =
      cylProb μ k w := by
  induction m with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by norm_num⟩} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext; dsimp only; have := x.2; omega
    rw [huniv, Finset.sum_singleton]
    simp
  | succ m ih =>
    have hpow : ∀ u : Fin (2 ^ m),
        w.1 * 2 ^ (m + 1) + 2 * u.1 = 2 * (w.1 * 2 ^ m + u.1) ∧
        w.1 * 2 ^ (m + 1) + (2 * u.1 + 1) = 2 * (w.1 * 2 ^ m + u.1) + 1 := by
      intro u; rw [pow_succ]; constructor <;> ring
    rw [sum_fin_pow_succ]
    have hterm : ∀ u : Fin (2 ^ m),
        cylProb μ (k + (m + 1)) ⟨w.1 * 2 ^ (m + 1) + 2 * u.1,
          mul_pow_add_lt w ⟨2 * u.1, by rw [pow_succ]; omega⟩⟩ +
        cylProb μ (k + (m + 1)) ⟨w.1 * 2 ^ (m + 1) + (2 * u.1 + 1),
          mul_pow_add_lt w ⟨2 * u.1 + 1, by rw [pow_succ]; omega⟩⟩ =
        cylProb μ (k + m) ⟨w.1 * 2 ^ m + u.1, mul_pow_add_lt w u⟩ := by
      intro u
      have hsp := cylProb_split μ (k + m) ⟨w.1 * 2 ^ m + u.1, mul_pow_add_lt w u⟩
      rw [hsp]
      congr 1 <;> congr 1 <;> apply Fin.ext <;> simp [(hpow u).1, (hpow u).2]
    simp_rw [hterm]
    exact ih

lemma cylProb_sum_univ (μ : Measure Path) [IsProbabilityMeasure μ] (k : ℕ) :
    ∑ w : Fin (2 ^ k), cylProb μ k w = 1 := by
  have h := cylProb_sum_ext μ 0 k ⟨0, by norm_num⟩
  rw [cylProb_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h0 : 0 + k = k := Nat.zero_add k
  have hcyl : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (x : Fin (2 ^ n₁)) (y : Fin (2 ^ n₂)),
      x.1 = y.1 → cylProb μ n₁ x = cylProb μ n₂ y := by
    intro n₁ n₂ hn x y hxy; subst hn; congr 1; exact Fin.ext hxy
  exact hcyl _ _ h0.symm _ _ (by simp)

end PrefixCylinders

section TreeTelescoping

/-- Elementary tree telescoping identity:
`∑_{k<K} ∑_w p_{k,w}² = ∑_{k<K} ∑_w 2(k+1) p_{k+1,2w} p_{k+1,2w+1} + K ∑_w p_{K,w}²`. -/
lemma tree_prob_sq_telescope (μ : Measure Path) [IsProbabilityMeasure μ] (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k), (cylProb μ k w) ^ 2 =
      (∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k),
        2 * ((k : ℝ) + 1) *
          cylProb μ (k + 1) ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩ *
          cylProb μ (k + 1) ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩) +
      (K : ℝ) * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hsplit_sum :
        ∑ w : Fin (2 ^ (K + 1)), (cylProb μ (K + 1) w) ^ 2 =
          ∑ w : Fin (2 ^ K),
            ((cylProb μ (K + 1) ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩) ^ 2 +
             (cylProb μ (K + 1) ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩) ^ 2) :=
      sum_fin_pow_succ _
    have hstep :
        (∑ w : Fin (2 ^ K),
          2 * ((K : ℝ) + 1) *
            cylProb μ (K + 1) ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩ *
            cylProb μ (K + 1) ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩) +
        ((K : ℝ) + 1) * ∑ w : Fin (2 ^ (K + 1)), (cylProb μ (K + 1) w) ^ 2 =
          ((K : ℝ) + 1) * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2 := by
      rw [hsplit_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hsp := cylProb_split μ K w
      rw [hsp]; ring
    push_cast
    linarith

/-- Bellman potential at tree depth `k`:
`Φ μ m Q k = ∑_{w : Fin (2^k)} ∑_{u, v : Fin (2^m)} Q[u, v] * p_{k+m, wu} * p_{k+m, wv}`. -/
noncomputable def bellmanPhi (μ : Measure Path) (m : ℕ)
    (Q : Fin (2 ^ m) → Fin (2 ^ m) → ℤ) (k : ℕ) : ℝ :=
  ∑ w : Fin (2 ^ k), ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
    (Q u v : ℝ) *
      cylProb μ (k + m) ⟨w.1 * 2 ^ m + u.1, by
        have := w.2; have := u.2; rw [pow_add]; nlinarith⟩ *
      cylProb μ (k + m) ⟨w.1 * 2 ^ m + v.1, by
        have := w.2; have := v.2; rw [pow_add]; nlinarith⟩

/-- Depth-`k` node sub-distribution `z_{k, w}(a) = p_{k+1+m, w * 2^(m+1) + a}`. -/
noncomputable def nodeSubProb (μ : Measure Path) (m k : ℕ) (w : Fin (2 ^ k))
    (a : Fin (2 ^ (m + 1))) : ℝ :=
  cylProb μ (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + a.1, by
    have hlen : 2 ^ (k + 1 + m) = 2 ^ k * 2 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
    rw [hlen]; have hw : w.1 + 1 ≤ 2 ^ k := w.2; have ha := a.2; nlinarith⟩

lemma nodeSubProb_nonneg (μ : Measure Path) (m k : ℕ) (w : Fin (2 ^ k))
    (a : Fin (2 ^ (m + 1))) : 0 ≤ nodeSubProb μ m k w a :=
  cylProb_nonneg _ _ _

lemma nodeSubProb_pair_sum (μ : Measure Path) [IsProbabilityMeasure μ]
    (m k : ℕ) (w : Fin (2 ^ k)) (u : Fin (2 ^ m)) :
    nodeSubProb μ m k w ⟨2 * u.1, by have := u.2; rw [pow_succ]; omega⟩ +
    nodeSubProb μ m k w ⟨2 * u.1 + 1, by have := u.2; rw [pow_succ]; omega⟩ =
      cylProb μ (k + m) ⟨w.1 * 2 ^ m + u.1, by
        have := w.2; have := u.2; rw [pow_add]; nlinarith⟩ := by
  have hsp := cylProb_split μ (k + m) ⟨w.1 * 2 ^ m + u.1, by
    have := w.2; have := u.2; rw [pow_add]; nlinarith⟩
  have hlen : k + 1 + m = (k + m) + 1 := by omega
  have h0 : w.1 * 2 ^ (m + 1) + 2 * u.1 = 2 * (w.1 * 2 ^ m + u.1) := by rw [pow_succ]; ring
  have h1 : w.1 * 2 ^ (m + 1) + (2 * u.1 + 1) = 2 * (w.1 * 2 ^ m + u.1) + 1 := by rw [pow_succ]; ring
  have hcyl : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (x : Fin (2 ^ n₁)) (y : Fin (2 ^ n₂)),
      x.1 = y.1 → cylProb μ n₁ x = cylProb μ n₂ y := by
    intro n₁ n₂ hn x y hxy; subst hn; congr 1; exact Fin.ext hxy
  rw [hsp]; unfold nodeSubProb
  congr 1
  · exact hcyl _ _ hlen _ _ h0
  · exact hcyl _ _ hlen _ _ h1

lemma bellmanPhi_step (μ : Measure Path) [IsProbabilityMeasure μ]
    (m : ℕ) (Q : Fin (2 ^ m) → Fin (2 ^ m) → ℤ) (k : ℕ) :
    bellmanPhi μ m Q k - bellmanPhi μ m Q (k + 1) =
      ∑ w : Fin (2 ^ k), ∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
        (ltQInt m Q a b : ℝ) * nodeSubProb μ m k w a * nodeSubProb μ m k w b := by
  have hcyl : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (x : Fin (2 ^ n₁)) (y : Fin (2 ^ n₂)),
      x.1 = y.1 → cylProb μ n₁ x = cylProb μ n₂ y := by
    intro n₁ n₂ hn x y hxy; subst hn; congr 1; exact Fin.ext hxy
  have hnode : ∀ w : Fin (2 ^ k),
      (∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
        (ltQInt m Q a b : ℝ) * nodeSubProb μ m k w a * nodeSubProb μ m k w b) =
      (∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
        (Q u v : ℝ) *
          cylProb μ (k + m) ⟨w.1 * 2 ^ m + u.1, by have := w.2; have := u.2; rw [pow_add]; nlinarith⟩ *
          cylProb μ (k + m) ⟨w.1 * 2 ^ m + v.1, by have := w.2; have := v.2; rw [pow_add]; nlinarith⟩) -
      ((∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
        (Q u v : ℝ) *
          cylProb μ (k + 1 + m) ⟨(2 * w.1) * 2 ^ m + u.1, by
            have := w.2; have := u.2; rw [pow_add, pow_succ]; nlinarith⟩ *
          cylProb μ (k + 1 + m) ⟨(2 * w.1) * 2 ^ m + v.1, by
            have := w.2; have := v.2; rw [pow_add, pow_succ]; nlinarith⟩) +
       (∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
        (Q u v : ℝ) *
          cylProb μ (k + 1 + m) ⟨(2 * w.1 + 1) * 2 ^ m + u.1, by
            have := w.2; have := u.2; rw [pow_add, pow_succ]; nlinarith⟩ *
          cylProb μ (k + 1 + m) ⟨(2 * w.1 + 1) * 2 ^ m + v.1, by
            have := w.2; have := v.2; rw [pow_add, pow_succ]; nlinarith⟩)) := by
    intro w
    set z := nodeSubProb μ m k w
    let baseTerm : Fin (2 ^ (m + 1)) → Fin (2 ^ (m + 1)) → ℝ := fun a b =>
      (Q ⟨a.1 / 2, by have ha := lt_of_lt_of_eq a.2 (pow_succ 2 m); omega⟩
         ⟨b.1 / 2, by have hb := lt_of_lt_of_eq b.2 (pow_succ 2 m); omega⟩ : ℝ) * z a * z b
    let subTerm : Fin (2 ^ (m + 1)) → Fin (2 ^ (m + 1)) → ℝ := fun a b =>
      if h1 : a.1 < 2 ^ m ∧ b.1 < 2 ^ m then
        (Q ⟨a.1, h1.1⟩ ⟨b.1, h1.2⟩ : ℝ) * z a * z b
      else if h2 : 2 ^ m ≤ a.1 ∧ 2 ^ m ≤ b.1 then
        (Q ⟨a.1 - 2 ^ m, by have ha := lt_of_lt_of_eq a.2 (pow_succ 2 m); omega⟩
           ⟨b.1 - 2 ^ m, by have hb := lt_of_lt_of_eq b.2 (pow_succ 2 m); omega⟩ : ℝ) * z a * z b
      else 0
    have hsplit_ab : ∀ a b,
        (ltQInt m Q a b : ℝ) * z a * z b = baseTerm a b - subTerm a b := by
      intro a b
      dsimp only [ltQInt, baseTerm, subTerm]
      split_ifs <;> try omega
      · push_cast; ring
      · push_cast; ring
      · ring
    simp_rw [hsplit_ab, Finset.sum_sub_distrib]
    congr 1
    · rw [sum_fin_pow_succ]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sum_fin_pow_succ, sum_fin_pow_succ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [baseTerm]
      have hu0 : (2 * u.1) / 2 = u.1 := by omega
      have hu1 : (2 * u.1 + 1) / 2 = u.1 := by omega
      have hv0 : (2 * v.1) / 2 = v.1 := by omega
      have hv1 : (2 * v.1 + 1) / 2 = v.1 := by omega
      have hf : ∀ (n₁ n₂ : ℕ) (hn₁ : n₁ < 2 ^ m) (hn₂ : n₂ < 2 ^ m),
          n₁ = u.1 → n₂ = v.1 → Q ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ = Q u v := by
        intro n₁ n₂ _ _ e1 e2; congr 1 <;> ext <;> assumption
      rw [hf _ _ _ _ hu0 hv0, hf _ _ _ _ hu0 hv1, hf _ _ _ _ hu1 hv0, hf _ _ _ _ hu1 hv1]
      have hpu := nodeSubProb_pair_sum μ m k w u
      have hpv := nodeSubProb_pair_sum μ m k w v
      dsimp only [z]
      rw [← hpu, ← hpv]; ring
    · rw [sum_fin_pow_succ_blocks]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [sum_fin_pow_succ_blocks]
        have hzero : ∑ v : Fin (2 ^ m),
            subTerm ⟨u.1, by rw [pow_succ]; omega⟩ ⟨2 ^ m + v.1, by rw [pow_succ]; omega⟩ = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          dsimp only [subTerm]
          have := u.2
          rw [dif_neg (by omega), dif_neg (by omega)]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [subTerm, z, nodeSubProb]
        rw [dif_pos ⟨u.2, v.2⟩]
        congr 1
        · congr 1; exact hcyl _ _ rfl _ _ (by dsimp only; rw [pow_succ 2 m]; ring)
        · exact hcyl _ _ rfl _ _ (by dsimp only; rw [pow_succ 2 m]; ring)
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [sum_fin_pow_succ_blocks]
        have hzero : ∑ v : Fin (2 ^ m),
            subTerm ⟨2 ^ m + u.1, by rw [pow_succ]; omega⟩ ⟨v.1, by rw [pow_succ]; omega⟩ = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          dsimp only [subTerm]
          have := v.2
          rw [dif_neg (by omega), dif_neg (by omega)]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [subTerm, z, nodeSubProb]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hu' : (⟨2 ^ m + u.1 - 2 ^ m, by have := u.2; omega⟩ : Fin (2 ^ m)) = u := by
          apply Fin.ext; dsimp only; omega
        have hv' : (⟨2 ^ m + v.1 - 2 ^ m, by have := v.2; omega⟩ : Fin (2 ^ m)) = v := by
          apply Fin.ext; dsimp only; omega
        rw [hu', hv']
        congr 1
        · congr 1; exact hcyl _ _ rfl _ _ (by dsimp only; rw [pow_succ 2 m]; ring)
        · exact hcyl _ _ rfl _ _ (by dsimp only; rw [pow_succ 2 m]; ring)
  simp_rw [hnode, Finset.sum_sub_distrib]
  unfold bellmanPhi
  congr 1
  rw [sum_fin_pow_succ]

lemma bellmanPhi_telescope (μ : Measure Path) [IsProbabilityMeasure μ]
    (m : ℕ) (Q : Fin (2 ^ m) → Fin (2 ^ m) → ℤ) (K : ℕ) :
    bellmanPhi μ m Q 0 - bellmanPhi μ m Q K =
      ∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k),
        ∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
          (ltQInt m Q a b : ℝ) * nodeSubProb μ m k w a * nodeSubProb μ m k w b := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, ← bellmanPhi_step μ m Q K]
    ring

lemma bellmanPhi_abs_le (μ : Measure Path) [IsProbabilityMeasure μ]
    (m : ℕ) (Q : Fin (2 ^ m) → Fin (2 ^ m) → ℤ) (B : ℝ)
    (hB : ∀ u v, |(Q u v : ℝ)| ≤ B) (hB0 : 0 ≤ B) (k : ℕ) :
    |bellmanPhi μ m Q k| ≤ B * ∑ w : Fin (2 ^ k), (cylProb μ k w) ^ 2 := by
  unfold bellmanPhi
  calc |∑ w : Fin (2 ^ k), ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m), _|
      ≤ ∑ w : Fin (2 ^ k), |∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m), _| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Fin (2 ^ k), B * (cylProb μ k w) ^ 2 := by
        refine Finset.sum_le_sum fun w _ => ?_
        have h1 : |∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
            (Q u v : ℝ) *
              cylProb μ (k + m) ⟨w.1 * 2 ^ m + u.1, by have := w.2; have := u.2; rw [pow_add]; nlinarith⟩ *
              cylProb μ (k + m) ⟨w.1 * 2 ^ m + v.1, by have := w.2; have := v.2; rw [pow_add]; nlinarith⟩| ≤
            ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
              B *
                cylProb μ (k + m) ⟨w.1 * 2 ^ m + u.1, by have := w.2; have := u.2; rw [pow_add]; nlinarith⟩ *
                cylProb μ (k + m) ⟨w.1 * 2 ^ m + v.1, by have := w.2; have := v.2; rw [pow_add]; nlinarith⟩ := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (cylProb_nonneg _ _ _),
            abs_of_nonneg (cylProb_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hB u v) (cylProb_nonneg _ _ _))
            (cylProb_nonneg _ _ _)
        refine le_trans h1 ?_
        have hsum := cylProb_sum_ext μ k m w
        rw [← hsum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
    _ = B * ∑ w : Fin (2 ^ k), (cylProb μ k w) ^ 2 := (Finset.mul_sum _ _ _).symm

end TreeTelescoping

section MeetingTimeLowerBounds

private lemma enatToENNReal_meetTime_ge {o : Orient} {p₁ p₂ : Path} {N : ℕ}
    (h : ∀ t < N, sep o p₁ p₂ t ≠ 0) :
    (N : ℝ≥0∞) ≤ enatToENNReal (meetTime o p₁ p₂) := by
  have hnat : (N : ℕ∞) ≤ meetTime o p₁ p₂ := by
    apply le_sInf
    rintro _ ⟨t, rfl, ht⟩
    refine Nat.cast_le.mpr ?_
    by_contra hlt
    exact h t (by omega) ht
  cases hm : meetTime o p₁ p₂ with
  | top => change (N : ℝ≥0∞) ≤ ⊤; exact le_top
  | coe n =>
    rw [hm] at hnat
    have hn : N ≤ n := Nat.cast_le.mp hnat
    simpa [enatToENNReal.eq_def] using (Nat.cast_le (α := ℝ≥0∞)).mpr hn

private lemma sep_pp_step_ge (y x : Path) (t : ℕ) :
    sep .pp y x t - 2 ≤ sep .pp y x (t + 1) := by
  simp only [sep, disp]
  cases x t <;> cases y t <;> simp [stepVal] <;> omega

private lemma sep_pp_add_ge (y x : Path) (t r : ℕ) :
    sep .pp y x t - 2 * (r : ℤ) ≤ sep .pp y x (t + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show t + (r + 1) = (t + r) + 1 by omega]
    have hs := sep_pp_step_ge y x (t + r)
    push_cast; linarith

private lemma cmatSpecAux_sound (m u v : ℕ) (y x : Path) (k : ℕ)
    (hsep : ∀ s ≤ m, sep .pp y x (k + 1 + s) = 4 - (wordDisp m v s - wordDisp m u s)) :
    ∀ t : ℕ, t ≤ m →
      (∀ s ≤ t, wordDisp m v s - wordDisp m u s < 4) →
      ∀ r < cmatSpecAux m u v t, sep .pp y x (k + 1 + r) ≠ 0 := by
  intro t
  induction hfuel : m - t generalizing t with
  | zero =>
    intro htm hprev r hr
    have hteq : t = m := by omega
    subst hteq
    rw [cmatSpecAux, ite_eq_right (by omega : ¬ (t < t))] at hr
    by_cases hrm : r ≤ t
    · rw [hsep r hrm]
      have := hprev r hrm
      omega
    · set Δ := wordDisp t v t - wordDisp t u t
      have hΔlt : Δ < 4 := hprev t (le_refl t)
      have hq : r - t < (4 - Δ).toNat / 2 := by omega
      have h2q : 2 * ((r - t : ℕ) : ℤ) < 4 - Δ := by omega
      have hge := sep_pp_add_ge y x (k + 1 + t) (r - t)
      rw [show k + 1 + t + (r - t) = k + 1 + r by omega, hsep t (le_refl t)] at hge
      omega
  | succ fuel ih =>
    intro htm hprev r hr
    have ht_lt : t < m := by omega
    rw [cmatSpecAux, ite_eq_left ht_lt] at hr
    by_cases hhit : wordDisp m v (t + 1) - wordDisp m u (t + 1) = 4
    · rw [ite_eq_left hhit] at hr
      rw [hsep r (by omega)]
      have := hprev r (by omega)
      omega
    · rw [ite_eq_right hhit] at hr
      have hlt_t : wordDisp m v (t + 1) - wordDisp m u (t + 1) < 4 := by
        have hprev_t := hprev t (le_refl t)
        have hstep_sep := sep_pp_step_ge y x (k + 1 + t)
        rw [show k + 1 + t + 1 = k + 1 + (t + 1) by omega,
          hsep t (by omega), hsep (t + 1) (by omega)] at hstep_sep
        have hev := even_sep .pp y x (k + 1 + (t + 1))
        rw [hsep (t + 1) (by omega)] at hev
        rcases hev with ⟨c, hc⟩
        omega
      refine ih (t + 1) (by omega) (by omega) ?_ r hr
      intro s hs
      rcases lt_or_eq_of_le hs with hlt | rfl
      · exact hprev s (Nat.le_of_lt_succ hlt)
      · exact hlt_t

lemma dirMeetingTime_ge_of_agree {K : ℕ} {w : Fin (2 ^ K)} {x y : Path}
    (hx : x ∈ cyl K w) (hy : y ∈ cyl K w) :
    (K : ℝ≥0∞) ≤ dirMeetingTime (pathToPure x) (pathToPure y) := by
  have hxy_code : prefixCode K x = prefixCode K y := hx.trans hy.symm
  have hsep_xy : ∀ t < K, sep .pp x y t ≠ 0 := fun t ht => by
    simp only [sep, prefixCode_eq_imp_disp_eq hxy_code (le_of_lt ht)]; omega
  have hsep_yx : ∀ t < K, sep .pp y x t ≠ 0 := fun t ht => by
    simp only [sep, prefixCode_eq_imp_disp_eq hxy_code (le_of_lt ht)]; omega
  have h1 : (K : ℝ≥0∞) ≤ orientedMeetingTime 1 1 (pathToPure x) (pathToPure y) := by
    simpa [Orient.delta1, Orient.delta2] using
      (orientedMeetingTime_pathToPure .pp x y).symm ▸ enatToENNReal_meetTime_ge hsep_xy
  have h2 : (K : ℝ≥0∞) ≤ orientedMeetingTime 1 1 (pathToPure y) (pathToPure x) := by
    simpa [Orient.delta1, Orient.delta2] using
      (orientedMeetingTime_pathToPure .pp y x).symm ▸ enatToENNReal_meetTime_ge hsep_yx
  unfold dirMeetingTime
  have hsum : (K : ℝ≥0∞) * 2 ≤
      orientedMeetingTime 1 1 (pathToPure x) (pathToPure y) +
      orientedMeetingTime 1 1 (pathToPure y) (pathToPure x) := by
    rw [mul_two]; exact add_le_add h1 h2
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)).mpr hsum

lemma dirMeetingTime_ge_of_split {k m : ℕ} {w : Fin (2 ^ k)} {u v : Fin (2 ^ m)} {x y : Path}
    (hx : x ∈ cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + u.1, mul_pow_succ_add_lt w u⟩)
    (hy : y ∈ cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + 2 ^ m + v.1, mul_pow_succ_add_half_lt w v⟩) :
    ENNReal.ofReal (((k : ℝ) + 1) + (cmatSpec m u.1 v.1 : ℝ) / 2) ≤
      dirMeetingTime (pathToPure x) (pathToPure y) := by
  have hx_val : (prefixCode (k + 1 + m) x).1 = w.1 * 2 ^ (m + 1) + u.1 := congrArg Fin.val hx
  have hy_val : (prefixCode (k + 1 + m) y).1 = w.1 * 2 ^ (m + 1) + 2 ^ m + v.1 := congrArg Fin.val hy
  have hpm : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  have hpm1 : 0 < 2 ^ (m + 1) := Nat.pos_of_ne_zero (by positivity)
  have hx_k : (prefixCode k x).1 = w.1 := by
    have hd := prefixCode_div_pow k (m + 1) x
    rw [show k + (m + 1) = k + 1 + m by omega, hx_val] at hd
    rw [← hd, mul_comm w.1 (2 ^ (m + 1)), Nat.mul_add_div hpm1,
      Nat.div_eq_of_lt (by have := u.2; rw [pow_succ]; omega), add_zero]
  have hy_k : (prefixCode k y).1 = w.1 := by
    have hd := prefixCode_div_pow k (m + 1) y
    rw [show k + (m + 1) = k + 1 + m by omega, hy_val] at hd
    rw [← hd, add_assoc, mul_comm w.1 (2 ^ (m + 1)), Nat.mul_add_div hpm1,
      Nat.div_eq_of_lt (by have := v.2; rw [pow_succ]; omega), add_zero]
  have hcode_k : prefixCode k x = prefixCode k y := Fin.ext (hx_k.trans hy_k.symm)
  have hx_k1 : (prefixCode (k + 1) x).1 = 2 * w.1 := by
    have hd := prefixCode_div_pow (k + 1) m x
    rw [hx_val, show w.1 * 2 ^ (m + 1) = 2 ^ m * (2 * w.1) by rw [pow_succ]; ring,
      Nat.mul_add_div hpm, Nat.div_eq_of_lt u.2, add_zero] at hd
    exact hd.symm
  have hy_k1 : (prefixCode (k + 1) y).1 = 2 * w.1 + 1 := by
    have hd := prefixCode_div_pow (k + 1) m y
    rw [hy_val, show w.1 * 2 ^ (m + 1) + 2 ^ m = 2 ^ m * (2 * w.1 + 1) by rw [pow_succ]; ring,
      Nat.mul_add_div hpm, Nat.div_eq_of_lt v.2, add_zero] at hd
    exact hd.symm
  have hxk_true : x k = true := by
    have hm := prefixCode_mod_two k x
    rw [hx_k1] at hm
    cases h : x k <;> simp_all
  have hyk_false : y k = false := by
    have hm := prefixCode_mod_two k y
    rw [hy_k1] at hm
    cases h : y k <;> simp_all
  have hx_mod : (prefixCode (k + 1 + m) x).1 % 2 ^ m = u.1 := by
    rw [hx_val, show w.1 * 2 ^ (m + 1) = 2 ^ m * (2 * w.1) by rw [pow_succ]; ring,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt u.2]
  have hy_mod : (prefixCode (k + 1 + m) y).1 % 2 ^ m = v.1 := by
    rw [hy_val, show w.1 * 2 ^ (m + 1) + 2 ^ m = 2 ^ m * (2 * w.1 + 1) by rw [pow_succ]; ring,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt v.2]
  have hdisp_k : disp x k = disp y k := prefixCode_eq_imp_disp_eq hcode_k (le_refl k)
  have hsep_xy : ∀ t < k + 1, sep .pp x y t ≠ 0 := fun t ht => by
    simp only [sep, prefixCode_eq_imp_disp_eq hcode_k (Nat.le_of_lt_succ ht)]; omega
  have hsep_yx_ext : ∀ s ≤ m,
      sep .pp y x (k + 1 + s) = 4 - (wordDisp m v.1 s - wordDisp m u.1 s) := by
    intro s hs
    have hdx := wordDisp_prefixCode_mod (k + 1) m x hs
    have hdy := wordDisp_prefixCode_mod (k + 1) m y hs
    rw [hx_mod] at hdx; rw [hy_mod] at hdy
    simp only [sep]
    have hdx1 : disp x (k + 1) = disp x k + 1 := by simp [disp, hxk_true, stepVal]
    have hdy1 : disp y (k + 1) = disp y k - 1 := by simp [disp, hyk_false, stepVal]; ring
    omega
  have hsep_yx : ∀ t < k + 1 + cmatSpec m u.1 v.1, sep .pp y x t ≠ 0 := by
    intro t ht
    by_cases htk : t ≤ k
    · simp only [sep, prefixCode_eq_imp_disp_eq hcode_k htk]; omega
    · set r := t - (k + 1)
      have htr : t = k + 1 + r := by omega
      rw [htr]
      exact cmatSpecAux_sound m u.1 v.1 y x k hsep_yx_ext 0 (Nat.zero_le m)
        (fun s hs => by
          have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
          rw [hs0]; simp [wordDisp])
        r (by unfold cmatSpec at ht; omega)
  have h1 : ((k + 1 : ℕ) : ℝ≥0∞) ≤ orientedMeetingTime 1 1 (pathToPure x) (pathToPure y) := by
    have h := enatToENNReal_meetTime_ge hsep_xy
    rw [← orientedMeetingTime_pathToPure .pp x y] at h
    simpa [Orient.delta1, Orient.delta2] using h
  have h2 : ((k + 1 + cmatSpec m u.1 v.1 : ℕ) : ℝ≥0∞) ≤
      orientedMeetingTime 1 1 (pathToPure y) (pathToPure x) := by
    have h := enatToENNReal_meetTime_ge hsep_yx
    rw [← orientedMeetingTime_pathToPure .pp y x] at h
    simpa [Orient.delta1, Orient.delta2] using h
  have hsum : ((2 * (k + 1) + cmatSpec m u.1 v.1 : ℕ) : ℝ≥0∞) ≤
      orientedMeetingTime 1 1 (pathToPure x) (pathToPure y) +
      orientedMeetingTime 1 1 (pathToPure y) (pathToPure x) := by
    calc ((2 * (k + 1) + cmatSpec m u.1 v.1 : ℕ) : ℝ≥0∞)
        = ((k + 1 : ℕ) : ℝ≥0∞) + ((k + 1 + cmatSpec m u.1 v.1 : ℕ) : ℝ≥0∞) := by
          rw [← Nat.cast_add]; congr 1; omega
      _ ≤ _ := add_le_add h1 h2
  have hlhs : ENNReal.ofReal (((k : ℝ) + 1) + (cmatSpec m u.1 v.1 : ℝ) / 2) =
      ((2 * (k + 1) + cmatSpec m u.1 v.1 : ℕ) : ℝ≥0∞) / 2 := by
    have hnn : (0 : ℝ) ≤ (2 * (k + 1) + cmatSpec m u.1 v.1 : ℕ) := Nat.cast_nonneg _
    rw [show (((k : ℝ) + 1) + (cmatSpec m u.1 v.1 : ℝ) / 2) =
        ((2 * (k + 1) + cmatSpec m u.1 v.1 : ℕ) : ℝ) / 2 by push_cast; ring]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [hlhs, dirMeetingTime]
  exact ENNReal.div_le_div_right hsum 2

lemma dirMeetingTime_comm (s₁ s₂ : PureStrategy) :
    dirMeetingTime s₁ s₂ = dirMeetingTime s₂ s₁ := by
  unfold dirMeetingTime; rw [add_comm]

end MeetingTimeLowerBounds

section IntegralLowerBound

private lemma sum_setLIntegral_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (S : ι → Set α) (T : Set α)
    (hmeas : ∀ i ∈ s, MeasurableSet (S i))
    (hsub : ∀ i ∈ s, S i ⊆ T)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (f : α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x in S i, f x ∂ν ≤ ∫⁻ x in T, f x ∂ν := by
  induction s using Finset.induction_on generalizing T with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj_a : Disjoint (S a) (⋃ i ∈ s, S i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hmeas_u : MeasurableSet (⋃ i ∈ s, S i) :=
      s.measurableSet_biUnion (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
    have hsub_s : ∀ i ∈ s, S i ⊆ ⋃ j ∈ s, S j :=
      fun i hi => Set.subset_biUnion_of_mem hi
    have hle_s := ih (⋃ j ∈ s, S j)
      (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
      hsub_s
      (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)
    calc (∫⁻ x in S a, f x ∂ν) + ∑ i ∈ s, ∫⁻ x in S i, f x ∂ν
        ≤ (∫⁻ x in S a, f x ∂ν) + ∫⁻ x in (⋃ i ∈ s, S i), f x ∂ν :=
          add_le_add (le_refl _) hle_s
      _ = ∫⁻ x in (S a ∪ ⋃ i ∈ s, S i), f x ∂ν :=
          (lintegral_union hmeas_u hdisj_a).symm
      _ ≤ ∫⁻ x in T, f x ∂ν :=
          lintegral_mono_set (Set.union_subset (hsub a (Finset.mem_insert_self _ _))
            (Set.iUnion₂_subset fun i hi => hsub i (Finset.mem_insert_of_mem hi)))

private lemma const_mul_prod_le_setLIntegral (μ : Measure Path) [IsProbabilityMeasure μ]
    {A B : Set Path} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {c : ℝ≥0∞} {f : Path × Path → ℝ≥0∞}
    (hfc : ∀ x ∈ A, ∀ y ∈ B, c ≤ f (x, y)) :
    c * (μ A * μ B) ≤ ∫⁻ p in A ×ˢ B, f p ∂(μ.prod μ) := by
  calc c * (μ A * μ B)
      = c * (μ.prod μ) (A ×ˢ B) := by rw [Measure.prod_prod]
    _ = ∫⁻ _ in A ×ˢ B, c ∂(μ.prod μ) := (setLIntegral_const (A ×ˢ B) c).symm
    _ ≤ ∫⁻ p in A ×ˢ B, f p ∂(μ.prod μ) :=
        lintegral_mono_ae
          (ae_restrict_of_forall_mem (hA.prod hB) fun ⟨x, y⟩ ⟨hx, hy⟩ => hfc x hx y hy)

private lemma disjoint_prod_left {α β : Type*} {A₁ A₂ : Set α} {B₁ B₂ : Set β}
    (h : Disjoint A₁ A₂) : Disjoint (A₁ ×ˢ B₁) (A₂ ×ˢ B₂) :=
  Set.disjoint_left.mpr fun ⟨x, _⟩ ⟨hx1, _⟩ ⟨hx2, _⟩ =>
    Set.disjoint_left.mp h hx1 hx2

/-- First disagreement at index `k`. -/
private def diffAt (k : ℕ) : Set (Path × Path) :=
  { p : Path × Path | prefixCode k p.1 = prefixCode k p.2 ∧ p.1 k ≠ p.2 k }

/-- Agreement on all indices `< K`. -/
private def agreeTo (K : ℕ) : Set (Path × Path) :=
  { p : Path × Path | prefixCode K p.1 = prefixCode K p.2 }

private lemma measurableSet_agreeTo (K : ℕ) : MeasurableSet (agreeTo K) := by
  have heq : agreeTo K = ⋃ w : Fin (2 ^ K), (cyl K w ×ˢ cyl K w) := by
    ext ⟨x, y⟩; simp [agreeTo, cyl, eq_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun w => (measurableSet_cyl K w).prod (measurableSet_cyl K w)

private lemma measurableSet_diffAt (k : ℕ) : MeasurableSet (diffAt k) := by
  have heq : diffAt k =
      ⋃ w : Fin (2 ^ k),
        ((cyl (k + 1) ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩ ×ˢ
          cyl (k + 1) ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩) ∪
         (cyl (k + 1) ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩ ×ˢ
          cyl (k + 1) ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩)) := by
    ext ⟨x, y⟩
    simp only [diffAt, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_union, Set.mem_prod,
      cyl, Fin.ext_iff, prefixCode]
    constructor
    · rintro ⟨hcode, hne⟩
      refine ⟨prefixCode k x, ?_⟩
      rw [← hcode]
      cases hx : x k <;> cases hy : y k <;> simp_all
    · rintro ⟨w, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
      · cases h1 : x k <;> cases h2 : y k <;> simp_all <;> omega
      · cases h1 : x k <;> cases h2 : y k <;> simp_all <;> omega
  rw [heq]
  exact MeasurableSet.iUnion fun w =>
    ((measurableSet_cyl _ _).prod (measurableSet_cyl _ _)).union
      ((measurableSet_cyl _ _).prod (measurableSet_cyl _ _))

/-- Key finite-depth Bellman integral inequality: for any probability measure `μ` on `Path`
with finite directed expected time `I = ∫⁻ dirMeetingTime d(μ × μ) < ⊤` (`V = I.toReal`),
both the tail diagonal sum and the full depth-`K` closing-cost sum are bounded by `V`. -/
lemma bellman_depth_bounds (μ : Measure Path) [IsProbabilityMeasure μ] (m K : ℕ)
    (hfin : ∫⁻ p : Path × Path, dirMeetingTime (pathToPure p.1) (pathToPure p.2) ∂(μ.prod μ) ≠ ⊤) :
    let V := (∫⁻ p : Path × Path, dirMeetingTime (pathToPure p.1) (pathToPure p.2) ∂(μ.prod μ)).toReal
    (K : ℝ) * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2 ≤ V ∧
    ∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k),
      ∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
        f1Real m a b * nodeSubProb μ m k w a * nodeSubProb μ m k w b ≤ V := by
  let f : Path × Path → ℝ≥0∞ := fun p => dirMeetingTime (pathToPure p.1) (pathToPure p.2)
  set I := ∫⁻ p : Path × Path, f p ∂(μ.prod μ)
  -- 1. Lower bound on `agreeTo K`
  have hdiag :
      (∑ w : Fin (2 ^ K), (K : ℝ≥0∞) * (μ (cyl K w) * μ (cyl K w))) ≤
        ∫⁻ p in agreeTo K, f p ∂(μ.prod μ) := by
    calc (∑ w : Fin (2 ^ K), (K : ℝ≥0∞) * (μ (cyl K w) * μ (cyl K w)))
        ≤ ∑ w : Fin (2 ^ K), ∫⁻ p in cyl K w ×ˢ cyl K w, f p ∂(μ.prod μ) :=
          Finset.sum_le_sum fun w _ =>
            const_mul_prod_le_setLIntegral μ (measurableSet_cyl K w) (measurableSet_cyl K w)
              fun x hx y hy => dirMeetingTime_ge_of_agree hx hy
      _ ≤ ∫⁻ p in agreeTo K, f p ∂(μ.prod μ) :=
          sum_setLIntegral_le Finset.univ (fun w => cyl K w ×ˢ cyl K w) (agreeTo K)
            (fun w _ => (measurableSet_cyl K w).prod (measurableSet_cyl K w))
            (fun w _ ⟨x, y⟩ ⟨hx, hy⟩ => hx.trans hy.symm)
            (fun w₁ _ w₂ _ hne => disjoint_prod_left (cyl_disjoint hne))
            f
  -- 2. Lower bound on `diffAt k`
  have hdiff : ∀ k : ℕ,
      (∑ w : Fin (2 ^ k), ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
        ENNReal.ofReal (((k : ℝ) + 1) + (cmatSpec m u.1 v.1 : ℝ) / 2) *
          (μ (cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + u.1, mul_pow_succ_add_lt w u⟩) *
           μ (cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + 2 ^ m + v.1, mul_pow_succ_add_half_lt w v⟩) +
           μ (cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + 2 ^ m + v.1, mul_pow_succ_add_half_lt w v⟩) *
           μ (cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + u.1, mul_pow_succ_add_lt w u⟩))) ≤
        ∫⁻ p in diffAt k, f p ∂(μ.prod μ) := by
    intro k
    let c0 (w : Fin (2 ^ k)) (u : Fin (2 ^ m)) : Set Path :=
      cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + u.1, mul_pow_succ_add_lt w u⟩
    let c1 (w : Fin (2 ^ k)) (v : Fin (2 ^ m)) : Set Path :=
      cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + 2 ^ m + v.1, mul_pow_succ_add_half_lt w v⟩
    have hc_disj : ∀ w₁ w₂ u₁ v₂, Disjoint (c0 w₁ u₁) (c1 w₂ v₂) := fun w₁ w₂ u₁ v₂ => by
      refine cyl_disjoint ?_
      intro h; have hv := congrArg Fin.val h; dsimp at hv
      have hu := u₁.2; have hv2 := v₂.2
      have hpm1 : 0 < 2 ^ (m + 1) := by positivity
      have hu' : u₁.1 < 2 ^ (m + 1) := by rw [pow_succ]; omega
      have hv' : 2 ^ m + v₂.1 < 2 ^ (m + 1) := by rw [pow_succ]; omega
      have hq : w₁.1 = w₂.1 := by
        have := congrArg (· / 2 ^ (m + 1)) hv
        rw [mul_comm w₁.1 _, Nat.mul_add_div hpm1, Nat.div_eq_of_lt hu',
            add_assoc, mul_comm w₂.1 _, Nat.mul_add_div hpm1, Nat.div_eq_of_lt hv'] at this
        omega
      rw [hq] at hv; omega
    have hrect_sub : ∀ w u v, (c0 w u ×ˢ c1 w v) ∪ (c1 w v ×ˢ c0 w u) ⊆ diffAt k := by
      intro w u v ⟨x, y⟩ hxy
      have hmem0 : ∀ p, p ∈ c0 w u → (prefixCode k p).1 = w.1 ∧ p k = true := by
        intro p hp
        have hpv : (prefixCode (k + 1 + m) p).1 = w.1 * 2 ^ (m + 1) + u.1 := congrArg Fin.val hp
        have hdk := prefixCode_div_pow k (m + 1) p
        rw [show k + (m + 1) = k + 1 + m by omega, hpv] at hdk
        have hpm1 : 0 < 2 ^ (m + 1) := by positivity
        have hpm : 0 < 2 ^ m := by positivity
        have hk : (prefixCode k p).1 = w.1 := by
          rw [← hdk, mul_comm w.1 _, Nat.mul_add_div hpm1,
            Nat.div_eq_of_lt (by have := u.2; rw [pow_succ]; omega), add_zero]
        have hdk1 := prefixCode_div_pow (k + 1) m p
        rw [hpv, show w.1 * 2 ^ (m + 1) = 2 ^ m * (2 * w.1) by rw [pow_succ]; ring,
          Nat.mul_add_div hpm, Nat.div_eq_of_lt u.2, add_zero] at hdk1
        have hm := prefixCode_mod_two k p
        rw [← hdk1] at hm
        refine ⟨hk, by cases h : p k <;> simp_all <;> omega⟩
      have hmem1 : ∀ p, p ∈ c1 w v → (prefixCode k p).1 = w.1 ∧ p k = false := by
        intro p hp
        have hpv : (prefixCode (k + 1 + m) p).1 = w.1 * 2 ^ (m + 1) + 2 ^ m + v.1 := congrArg Fin.val hp
        have hdk := prefixCode_div_pow k (m + 1) p
        rw [show k + (m + 1) = k + 1 + m by omega, hpv] at hdk
        have hpm1 : 0 < 2 ^ (m + 1) := by positivity
        have hpm : 0 < 2 ^ m := by positivity
        have hk : (prefixCode k p).1 = w.1 := by
          rw [← hdk, add_assoc, mul_comm w.1 _, Nat.mul_add_div hpm1,
            Nat.div_eq_of_lt (by have := v.2; rw [pow_succ]; omega), add_zero]
        have hdk1 := prefixCode_div_pow (k + 1) m p
        rw [hpv, show w.1 * 2 ^ (m + 1) + 2 ^ m = 2 ^ m * (2 * w.1 + 1) by rw [pow_succ]; ring,
          Nat.mul_add_div hpm, Nat.div_eq_of_lt v.2, add_zero] at hdk1
        have hm := prefixCode_mod_two k p
        rw [← hdk1] at hm
        refine ⟨hk, by cases h : p k <;> simp_all <;> omega⟩
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨hxk, hxt⟩ := hmem0 x hx
        obtain ⟨hyk, hyf⟩ := hmem1 y hy
        exact ⟨Fin.ext (hxk.trans hyk.symm), by simp [hxt, hyf]⟩
      · obtain ⟨hxf, hxt⟩ := hmem1 x hx
        obtain ⟨hyk, hyt⟩ := hmem0 y hy
        exact ⟨Fin.ext (hxf.trans hyk.symm), by simp [hxt, hyt]⟩
    -- Flatten `(w, u, v)` into `Fin (2^k) × Fin (2^m) × Fin (2^m)`
    let S : Fin (2 ^ k) × Fin (2 ^ m) × Fin (2 ^ m) → Set (Path × Path) :=
      fun ⟨w, u, v⟩ => (c0 w u ×ˢ c1 w v) ∪ (c1 w v ×ˢ c0 w u)
    have hflat_le :
        ∑ t : Fin (2 ^ k) × Fin (2 ^ m) × Fin (2 ^ m),
          ENNReal.ofReal (((k : ℝ) + 1) + (cmatSpec m t.2.1.1 t.2.2.1 : ℝ) / 2) *
            (μ (c0 t.1 t.2.1) * μ (c1 t.1 t.2.2) + μ (c1 t.1 t.2.2) * μ (c0 t.1 t.2.1)) ≤
        ∫⁻ p in diffAt k, f p ∂(μ.prod μ) := by
      refine le_trans (Finset.sum_le_sum fun ⟨w, u, v⟩ _ => ?_)
        (sum_setLIntegral_le Finset.univ S (diffAt k) ?_ ?_ ?_ f)
      · rw [mul_add, lintegral_union ((measurableSet_cyl _ _).prod (measurableSet_cyl _ _))
            (disjoint_prod_left (hc_disj w w u v))]
        refine add_le_add ?_ ?_
        · exact const_mul_prod_le_setLIntegral μ (measurableSet_cyl _ _) (measurableSet_cyl _ _)
            fun x hx y hy => dirMeetingTime_ge_of_split hx hy
        · exact const_mul_prod_le_setLIntegral μ (measurableSet_cyl _ _) (measurableSet_cyl _ _)
            fun x hx y hy => by
              change _ ≤ dirMeetingTime (pathToPure x) (pathToPure y)
              rw [dirMeetingTime_comm]
              exact dirMeetingTime_ge_of_split hy hx
      · rintro ⟨w, u, v⟩ _
        exact ((measurableSet_cyl _ _).prod (measurableSet_cyl _ _)).union
          ((measurableSet_cyl _ _).prod (measurableSet_cyl _ _))
      · rintro ⟨w, u, v⟩ _; exact hrect_sub w u v
      · rintro ⟨w₁, u₁, v₁⟩ _ ⟨w₂, u₂, v₂⟩ _ hne
        have hc0_eq : ∀ p, p ∈ c0 w₁ u₁ → p ∈ c0 w₂ u₂ → w₁ = w₂ ∧ u₁ = u₂ := by
          intro p h1 h2
          have hv : w₁.1 * 2 ^ (m + 1) + u₁.1 = w₂.1 * 2 ^ (m + 1) + u₂.1 :=
            congrArg Fin.val (h1.symm.trans h2)
          have hpm1 : 0 < 2 ^ (m + 1) := by positivity
          have hu1 : u₁.1 < 2 ^ (m + 1) := by have := u₁.2; rw [pow_succ]; omega
          have hu2 : u₂.1 < 2 ^ (m + 1) := by have := u₂.2; rw [pow_succ]; omega
          have hw : w₁.1 = w₂.1 := by
            have := congrArg (· / 2 ^ (m + 1)) hv
            rw [mul_comm w₁.1 _, Nat.mul_add_div hpm1, Nat.div_eq_of_lt hu1,
                mul_comm w₂.1 _, Nat.mul_add_div hpm1, Nat.div_eq_of_lt hu2] at this
            omega
          rw [hw] at hv
          exact ⟨Fin.ext hw, Fin.ext (by omega)⟩
        have hc1_eq : ∀ p, p ∈ c1 w₁ v₁ → p ∈ c1 w₂ v₂ → w₁ = w₂ ∧ v₁ = v₂ := by
          intro p h1 h2
          have hv : w₁.1 * 2 ^ (m + 1) + 2 ^ m + v₁.1 = w₂.1 * 2 ^ (m + 1) + 2 ^ m + v₂.1 :=
            congrArg Fin.val (h1.symm.trans h2)
          have hpm1 : 0 < 2 ^ (m + 1) := by positivity
          have hv1 : 2 ^ m + v₁.1 < 2 ^ (m + 1) := by have := v₁.2; rw [pow_succ]; omega
          have hv2 : 2 ^ m + v₂.1 < 2 ^ (m + 1) := by have := v₂.2; rw [pow_succ]; omega
          have hw : w₁.1 = w₂.1 := by
            have := congrArg (· / 2 ^ (m + 1)) hv
            rw [add_assoc, mul_comm w₁.1 _, Nat.mul_add_div hpm1, Nat.div_eq_of_lt hv1,
                add_assoc, mul_comm w₂.1 _, Nat.mul_add_div hpm1, Nat.div_eq_of_lt hv2] at this
            omega
          rw [hw] at hv
          exact ⟨Fin.ext hw, Fin.ext (by omega)⟩
        rw [Set.disjoint_left]
        rintro ⟨x, y⟩ (⟨hx1, hy1⟩ | ⟨hx1, hy1⟩) (⟨hx2, hy2⟩ | ⟨hx2, hy2⟩)
        · obtain ⟨rfl, rfl⟩ := hc0_eq x hx1 hx2
          obtain ⟨_, rfl⟩ := hc1_eq y hy1 hy2
          exact hne rfl
        · exact Set.disjoint_left.mp (hc_disj w₁ w₂ u₁ v₂) hx1 hx2
        · exact Set.disjoint_left.mp (hc_disj w₂ w₁ u₂ v₁) hx2 hx1
        · obtain ⟨rfl, rfl⟩ := hc1_eq x hx1 hx2
          obtain ⟨_, rfl⟩ := hc0_eq y hy1 hy2
          exact hne rfl
    simpa only [Fintype.sum_prod_type] using hflat_le
  -- 3. Combine `diffAt k` (`k < K`) and `agreeTo K`
  have hdiff_disj : ∀ k₁ ∈ Finset.range K, ∀ k₂ ∈ Finset.range K, k₁ ≠ k₂ →
      Disjoint (diffAt k₁) (diffAt k₂) := by
    intro k₁ _ k₂ _ hne
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨h1c, h1n⟩ ⟨h2c, h2n⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1n (prefixCode_eq_imp_step_eq h2c hlt)
    · exact h2n (prefixCode_eq_imp_step_eq h1c hgt)
  have hdiff_agree_disj : Disjoint (⋃ k ∈ Finset.range K, diffAt k) (agreeTo K) := by
    rw [Set.disjoint_iUnion₂_left]
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, hne⟩ hag
    exact hne (prefixCode_eq_imp_step_eq hag hk)
  have htotal_enn :
      (∑ k ∈ Finset.range K, ∫⁻ p in diffAt k, f p ∂(μ.prod μ)) +
        (∫⁻ p in agreeTo K, f p ∂(μ.prod μ)) ≤ I := by
    have h1 := sum_setLIntegral_le (ν := μ.prod μ) (Finset.range K) diffAt (⋃ k ∈ Finset.range K, diffAt k)
      (fun k _ => measurableSet_diffAt k)
      (fun k hk => Set.subset_biUnion_of_mem hk)
      hdiff_disj f
    calc _ ≤ (∫⁻ p in ⋃ k ∈ Finset.range K, diffAt k, f p ∂(μ.prod μ)) +
              (∫⁻ p in agreeTo K, f p ∂(μ.prod μ)) := add_le_add h1 (le_refl _)
      _ = ∫⁻ p in (⋃ k ∈ Finset.range K, diffAt k) ∪ agreeTo K, f p ∂(μ.prod μ) :=
            (lintegral_union (measurableSet_agreeTo K) hdiff_agree_disj).symm
      _ ≤ ∫⁻ p, f p ∂(μ.prod μ) := setLIntegral_le_lintegral _ _
  -- 4. Convert to `ℝ` via `ENNReal.toReal`
  have hdiag_real : (K : ℝ) * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2 ≤
      (∫⁻ p in agreeTo K, f p ∂(μ.prod μ)).toReal := by
    have hfin_ag : ∫⁻ p in agreeTo K, f p ∂(μ.prod μ) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)
    have hle := ENNReal.toReal_mono hfin_ag hdiag
    have hlhs : (∑ w : Fin (2 ^ K), (K : ℝ≥0∞) * (μ (cyl K w) * μ (cyl K w))).toReal =
        (K : ℝ) * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2 := by
      rw [ENNReal.toReal_sum (fun w _ =>
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top K)
          (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, sq]; rfl
    linarith
  have hdiff_real : ∀ k ∈ Finset.range K,
      (∑ w : Fin (2 ^ k), ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
        (((k : ℝ) + 1) + (cmatSpec m u.1 v.1 : ℝ) / 2) *
          (2 * nodeSubProb μ m k w ⟨u.1, by have := u.2; rw [pow_succ]; omega⟩ *
               nodeSubProb μ m k w ⟨2 ^ m + v.1, by have := v.2; rw [pow_succ]; omega⟩)) ≤
        (∫⁻ p in diffAt k, f p ∂(μ.prod μ)).toReal := by
    intro k _
    have hfin_dk : ∫⁻ p in diffAt k, f p ∂(μ.prod μ) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)
    have hle := ENNReal.toReal_mono hfin_dk (hdiff k)
    have hnn : ∀ u v : Fin (2 ^ m), (0 : ℝ) ≤ ((k : ℝ) + 1) + (cmatSpec m u.1 v.1 : ℝ) / 2 :=
      fun u v => by positivity
    have hlhs_eq :
        (∑ w : Fin (2 ^ k), ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
          ENNReal.ofReal (((k : ℝ) + 1) + (cmatSpec m u.1 v.1 : ℝ) / 2) *
            (μ (cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + u.1, mul_pow_succ_add_lt w u⟩) *
             μ (cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + 2 ^ m + v.1, mul_pow_succ_add_half_lt w v⟩) +
             μ (cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + 2 ^ m + v.1, mul_pow_succ_add_half_lt w v⟩) *
             μ (cyl (k + 1 + m) ⟨w.1 * 2 ^ (m + 1) + u.1, mul_pow_succ_add_lt w u⟩))).toReal =
        ∑ w : Fin (2 ^ k), ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
          (((k : ℝ) + 1) + (cmatSpec m u.1 v.1 : ℝ) / 2) *
            (2 * nodeSubProb μ m k w ⟨u.1, by have := u.2; rw [pow_succ]; omega⟩ *
                 nodeSubProb μ m k w ⟨2 ^ m + v.1, by have := v.2; rw [pow_succ]; omega⟩) := by
      have hterm_ne : ∀ (r : ℝ) (A B : Set Path),
          ENNReal.ofReal r * (μ A * μ B + μ B * μ A) ≠ ⊤ := fun r A B =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top (measure_ne_top μ A) (measure_ne_top μ B),
             ENNReal.mul_ne_top (measure_ne_top μ B) (measure_ne_top μ A)⟩)
      rw [ENNReal.toReal_sum (fun w _ =>
        ENNReal.sum_ne_top.mpr fun u _ =>
          ENNReal.sum_ne_top.mpr fun v _ => hterm_ne _ _ _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [ENNReal.toReal_sum (fun u _ =>
        ENNReal.sum_ne_top.mpr fun v _ => hterm_ne _ _ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ENNReal.toReal_sum (fun v _ => hterm_ne _ _ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn u v),
        ENNReal.toReal_add
          (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))
          (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      have hidx : (⟨w.1 * 2 ^ (m + 1) + (2 ^ m + v.1), by
          have := mul_pow_succ_add_half_lt w v; omega⟩ :
          Fin (2 ^ (k + 1 + m))) =
        ⟨w.1 * 2 ^ (m + 1) + 2 ^ m + v.1, mul_pow_succ_add_half_lt w v⟩ := by
        apply Fin.ext; dsimp only; omega
      unfold nodeSubProb cylProb
      simp only [hidx]; ring
    linarith
  have hsum_total :
      (∑ k ∈ Finset.range K, (∫⁻ p in diffAt k, f p ∂(μ.prod μ)).toReal) +
        (∫⁻ p in agreeTo K, f p ∂(μ.prod μ)).toReal ≤ I.toReal := by
    have hfin_ag : ∫⁻ p in agreeTo K, f p ∂(μ.prod μ) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)
    have hfin_dk : ∀ k ∈ Finset.range K, ∫⁻ p in diffAt k, f p ∂(μ.prod μ) ≠ ⊤ :=
      fun k _ => ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.toReal_sum hfin_dk,
      ← ENNReal.toReal_add (ENNReal.sum_ne_top.mpr hfin_dk) hfin_ag]
    exact ENNReal.toReal_mono hfin htotal_enn
  have hdiag_le_V : (K : ℝ) * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2 ≤ I.toReal :=
    le_trans hdiag_real (le_trans (le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)) hsum_total)
  refine ⟨hdiag_le_V, ?_⟩
  -- 5. Rewrite `∑ f1Real * z * z` via `tree_prob_sq_telescope`
  have hf1_eq : ∀ k (w : Fin (2 ^ k)),
      ∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
        f1Real m a b * nodeSubProb μ m k w a * nodeSubProb μ m k w b =
      (cylProb μ k w) ^ 2 +
        ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
          (cmatSpec m u.1 v.1 : ℝ) *
            nodeSubProb μ m k w ⟨u.1, by have := u.2; rw [pow_succ]; omega⟩ *
            nodeSubProb μ m k w ⟨2 ^ m + v.1, by have := v.2; rw [pow_succ]; omega⟩ := by
    intro k w
    set z := nodeSubProb μ m k w
    have hsum_z : ∑ a : Fin (2 ^ (m + 1)), z a = cylProb μ k w := by
      have h := cylProb_sum_ext μ k (m + 1) w
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold z nodeSubProb
      have hlen : k + 1 + m = k + (m + 1) := by omega
      have hcyl : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (x : Fin (2 ^ n₁)) (y : Fin (2 ^ n₂)),
          x.1 = y.1 → cylProb μ n₁ x = cylProb μ n₂ y := by
        intro n₁ n₂ hn x y hxy; subst hn; congr 1; exact Fin.ext hxy
      exact hcyl _ _ hlen _ _ rfl
    let cHalf : Fin (2 ^ (m + 1)) → Fin (2 ^ (m + 1)) → ℝ := fun a b =>
      if a.1 < 2 ^ m ∧ 2 ^ m ≤ b.1 then (cmatSpec m a.1 (b.1 - 2 ^ m) : ℝ) / 2
      else if 2 ^ m ≤ a.1 ∧ b.1 < 2 ^ m then (cmatSpec m b.1 (a.1 - 2 ^ m) : ℝ) / 2
      else 0
    have hdecomp : ∀ a b, f1Real m a b * z a * z b = z a * z b + cHalf a b * z a * z b := by
      intro a b; dsimp only [f1Real, cHalf]
      split_ifs <;> ring
    simp_rw [hdecomp, Finset.sum_add_distrib]
    congr 1
    · rw [← hsum_z, sq, Finset.sum_mul_sum]
    · rw [sum_fin_pow_succ_blocks]
      have hpart1 :
          ∑ u : Fin (2 ^ m), ∑ b : Fin (2 ^ (m + 1)),
            cHalf ⟨u.1, by rw [pow_succ]; omega⟩ b * z ⟨u.1, by rw [pow_succ]; omega⟩ * z b =
          ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
            ((cmatSpec m u.1 v.1 : ℝ) / 2) *
              z ⟨u.1, by rw [pow_succ]; omega⟩ * z ⟨2 ^ m + v.1, by rw [pow_succ]; omega⟩ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sum_fin_pow_succ_blocks]
        have hz0 : ∑ v : Fin (2 ^ m),
            cHalf ⟨u.1, by rw [pow_succ]; omega⟩ ⟨v.1, by rw [pow_succ]; omega⟩ *
              z ⟨u.1, by rw [pow_succ]; omega⟩ * z ⟨v.1, by rw [pow_succ]; omega⟩ = 0 :=
          Finset.sum_eq_zero fun v _ => by
            dsimp only [cHalf]; have := u.2; have := v.2
            rw [if_neg (by omega), if_neg (by omega)]; ring
        rw [hz0, zero_add]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [cHalf]; have := u.2
        rw [if_pos (by omega), show 2 ^ m + v.1 - 2 ^ m = v.1 by omega]
      have hpart2 :
          ∑ v : Fin (2 ^ m), ∑ b : Fin (2 ^ (m + 1)),
            cHalf ⟨2 ^ m + v.1, by rw [pow_succ]; omega⟩ b *
              z ⟨2 ^ m + v.1, by rw [pow_succ]; omega⟩ * z b =
          ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
            ((cmatSpec m u.1 v.1 : ℝ) / 2) *
              z ⟨u.1, by rw [pow_succ]; omega⟩ * z ⟨2 ^ m + v.1, by rw [pow_succ]; omega⟩ := by
        have hinner : ∀ v : Fin (2 ^ m),
            ∑ b : Fin (2 ^ (m + 1)),
              cHalf ⟨2 ^ m + v.1, by rw [pow_succ]; omega⟩ b *
                z ⟨2 ^ m + v.1, by rw [pow_succ]; omega⟩ * z b =
            ∑ u : Fin (2 ^ m),
              ((cmatSpec m u.1 v.1 : ℝ) / 2) *
                z ⟨u.1, by rw [pow_succ]; omega⟩ * z ⟨2 ^ m + v.1, by rw [pow_succ]; omega⟩ := by
          intro v
          rw [sum_fin_pow_succ_blocks]
          have hz0 : ∑ u : Fin (2 ^ m),
              cHalf ⟨2 ^ m + v.1, by rw [pow_succ]; omega⟩ ⟨2 ^ m + u.1, by rw [pow_succ]; omega⟩ *
                z ⟨2 ^ m + v.1, by rw [pow_succ]; omega⟩ *
                z ⟨2 ^ m + u.1, by rw [pow_succ]; omega⟩ = 0 :=
            Finset.sum_eq_zero fun u _ => by
              dsimp only [cHalf]
              rw [if_neg (by omega), if_neg (by omega)]; ring
          rw [hz0, add_zero]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [cHalf]; have := u.2
          rw [if_neg (by omega), if_pos (by omega), show 2 ^ m + v.1 - 2 ^ m = v.1 by omega]
          ring
        simp_rw [hinner]
        exact Finset.sum_comm
      rw [hpart1, hpart2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
  have hmargin : ∀ (k : ℕ) (w : Fin (2 ^ k)),
      2 * ((k : ℝ) + 1) *
        cylProb μ (k + 1) ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩ *
        cylProb μ (k + 1) ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩ =
      ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
        ((k : ℝ) + 1) *
          (2 * nodeSubProb μ m k w ⟨u.1, by have := u.2; rw [pow_succ]; omega⟩ *
               nodeSubProb μ m k w ⟨2 ^ m + v.1, by have := v.2; rw [pow_succ]; omega⟩) := by
    intro k w
    have hs0 := cylProb_sum_ext μ (k + 1) m
      ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩
    have hs1 := cylProb_sum_ext μ (k + 1) m
      ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩
    have heq0 : ∀ u : Fin (2 ^ m),
        cylProb μ (k + 1 + m) ⟨(2 * w.1) * 2 ^ m + u.1, mul_pow_add_lt ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩ u⟩ =
        nodeSubProb μ m k w ⟨u.1, by have := u.2; rw [pow_succ]; omega⟩ := fun u => by
      unfold nodeSubProb; congr 1; apply Fin.ext; dsimp only; rw [pow_succ]; ring
    have heq1 : ∀ v : Fin (2 ^ m),
        cylProb μ (k + 1 + m) ⟨(2 * w.1 + 1) * 2 ^ m + v.1, mul_pow_add_lt ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩ v⟩ =
        nodeSubProb μ m k w ⟨2 ^ m + v.1, by have := v.2; rw [pow_succ]; omega⟩ := fun v => by
      unfold nodeSubProb; congr 1; apply Fin.ext; dsimp only; rw [pow_succ]; ring
    simp_rw [heq0] at hs0; simp_rw [heq1] at hs1
    rw [← hs0, ← hs1, mul_assoc (2 * ((k : ℝ) + 1)), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hrewrite :
      (∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k),
        ∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
          f1Real m a b * nodeSubProb μ m k w a * nodeSubProb μ m k w b) =
      (∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k), ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
        (((k : ℝ) + 1) + (cmatSpec m u.1 v.1 : ℝ) / 2) *
          (2 * nodeSubProb μ m k w ⟨u.1, by have := u.2; rw [pow_succ]; omega⟩ *
               nodeSubProb μ m k w ⟨2 ^ m + v.1, by have := v.2; rw [pow_succ]; omega⟩)) +
      (K : ℝ) * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2 := by
    simp_rw [hf1_eq, Finset.sum_add_distrib]
    rw [tree_prob_sq_telescope μ K]
    have hcombine :
        (∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k),
          2 * ((k : ℝ) + 1) *
            cylProb μ (k + 1) ⟨2 * w.1, by have := w.2; rw [pow_succ]; omega⟩ *
            cylProb μ (k + 1) ⟨2 * w.1 + 1, by have := w.2; rw [pow_succ]; omega⟩) +
        (∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k), ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
          (cmatSpec m u.1 v.1 : ℝ) *
            nodeSubProb μ m k w ⟨u.1, by have := u.2; rw [pow_succ]; omega⟩ *
            nodeSubProb μ m k w ⟨2 ^ m + v.1, by have := v.2; rw [pow_succ]; omega⟩) =
        ∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k), ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m),
          (((k : ℝ) + 1) + (cmatSpec m u.1 v.1 : ℝ) / 2) *
            (2 * nodeSubProb μ m k w ⟨u.1, by have := u.2; rw [pow_succ]; omega⟩ *
                 nodeSubProb μ m k w ⟨2 ^ m + v.1, by have := v.2; rw [pow_succ]; omega⟩) := by
      simp_rw [hmargin]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  rw [hrewrite]
  exact le_trans (add_le_add (Finset.sum_le_sum hdiff_real) hdiag_real) hsum_total

end IntegralLowerBound

section MainLowerBound

/-- **General Bellman-certificate lower bound on `directedRendezvousValue`**. -/
theorem directedRendezvousValue_ge_of_bellman
    (m : ℕ) (Q : Fin (2 ^ m) → Fin (2 ^ m) → ℤ)
    (Pnum Qden Dscale : ℝ) (hQden : 0 < Qden) (hDscale : 0 ≤ Dscale)
    (hRoot : ∀ z : Fin (2 ^ m) → ℝ, (∀ u, 0 ≤ z u) →
      Pnum * (∑ u : Fin (2 ^ m), z u) ^ 2 ≤
        2 * Dscale * ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m), (Q u v : ℝ) * z u * z v)
    (hStep : ∀ z : Fin (2 ^ (m + 1)) → ℝ, (∀ a, 0 ≤ z a) →
      2 * Dscale * ∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
          (ltQInt m Q a b : ℝ) * z a * z b ≤
        Qden * ∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
          f1Real m a b * z a * z b) :
    ENNReal.ofReal (Pnum / Qden) ≤ directedRendezvousValue := by
  rw [directedRendezvousValue_eq_gridInf]
  refine le_iInf fun μ => le_iInf fun hμ => ?_
  haveI : IsProbabilityMeasure μ := hμ
  -- Pull `dirExpectedTime` on `μ.map pathToPure` back to `μ.prod μ`
  have hexp_eq :
      dirExpectedTime ⟨μ.map pathToPure,
        (Measure.isProbabilityMeasure_map_iff measurable_pathToPure.aemeasurable).2 hμ⟩ =
      ∫⁻ p : Path × Path, dirMeetingTime (pathToPure p.1) (pathToPure p.2) ∂(μ.prod μ) := by
    unfold dirExpectedTime
    have : IsProbabilityMeasure (μ.map pathToPure) :=
      (Measure.isProbabilityMeasure_map_iff measurable_pathToPure.aemeasurable).2 hμ
    dsimp only []
    rw [lintegral_prod _ measurable_dirMeetingTime.aemeasurable]
    have hprod_eq :
        (∫⁻ p : Path × Path, dirMeetingTime (pathToPure p.1) (pathToPure p.2) ∂(μ.prod μ)) =
          ∫⁻ p₁, ∫⁻ p₂, dirMeetingTime (pathToPure p₁) (pathToPure p₂) ∂μ ∂μ :=
      lintegral_prod (fun p : Path × Path => dirMeetingTime (pathToPure p.1) (pathToPure p.2))
        (measurable_dirMeetingTime.comp
          (measurable_pathToPure.prodMap measurable_pathToPure)).aemeasurable
    rw [hprod_eq]
    have hinner : ∀ s₁ : PureStrategy,
        ∫⁻ s₂, dirMeetingTime s₁ s₂ ∂(μ.map pathToPure) =
          ∫⁻ p₂, dirMeetingTime s₁ (pathToPure p₂) ∂μ := fun s₁ =>
      lintegral_map
        (measurable_dirMeetingTime.comp (Measurable.prodMk measurable_const measurable_id))
        measurable_pathToPure
    simp_rw [hinner]
    have houter_meas : Measurable (fun s₁ : PureStrategy =>
        ∫⁻ p₂, dirMeetingTime s₁ (pathToPure p₂) ∂μ) :=
      (measurable_dirMeetingTime.comp
        (measurable_fst.prodMk (measurable_pathToPure.comp measurable_snd))).lintegral_prod_right'
    exact lintegral_map houter_meas measurable_pathToPure
  rw [hexp_eq]
  set I := ∫⁻ p : Path × Path, dirMeetingTime (pathToPure p.1) (pathToPure p.2) ∂(μ.prod μ)
  by_cases htop : I = ⊤
  · rw [htop]; exact le_top
  set V := I.toReal
  have hV_eq : I = ENNReal.ofReal V := (ENNReal.ofReal_toReal htop).symm
  rw [hV_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hQden]
  -- Upper bound `B` on `|Q u v|`
  let B : ℝ := ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m), |(Q u v : ℝ)|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : ∀ u v, |(Q u v : ℝ)| ≤ B := fun u v =>
    le_trans (Finset.single_le_sum (fun v' _ => abs_nonneg (Q u v' : ℝ)) (Finset.mem_univ v))
      (Finset.single_le_sum (f := fun u' => ∑ v' : Fin (2 ^ m), |(Q u' v' : ℝ)|)
        (fun u' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ u))
  -- For every `K : ℕ`, `K * (Pnum - Qden * V) ≤ 2 * Dscale * B * V`
  have hkey : ∀ K : ℕ, (K : ℝ) * (Pnum - Qden * V) ≤ 2 * Dscale * B * V := by
    intro K
    obtain ⟨hdiag, hcost⟩ := bellman_depth_bounds μ m K htop
    have hphi0 : Pnum ≤ 2 * Dscale * bellmanPhi μ m Q 0 := by
      have hr := hRoot (cylProb μ m) (cylProb_nonneg μ m)
      rw [cylProb_sum_univ μ m, one_pow, mul_one] at hr
      have hp0 : bellmanPhi μ m Q 0 =
          ∑ u : Fin (2 ^ m), ∑ v : Fin (2 ^ m), (Q u v : ℝ) * cylProb μ m u * cylProb μ m v := by
        unfold bellmanPhi
        have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by norm_num⟩} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          apply Fin.ext; dsimp only; have := x.2; omega
        rw [huniv, Finset.sum_singleton]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hcyl : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (x : Fin (2 ^ n₁)) (y : Fin (2 ^ n₂)),
            x.1 = y.1 → cylProb μ n₁ x = cylProb μ n₂ y := by
          intro n₁ n₂ hn x y hxy; subst hn; congr 1; exact Fin.ext hxy
        congr 1
        · congr 1; exact hcyl _ _ (Nat.zero_add m) _ _ (by simp)
        · exact hcyl _ _ (Nat.zero_add m) _ _ (by simp)
      rw [hp0]; linarith
    have htele : 2 * Dscale * (bellmanPhi μ m Q 0 - bellmanPhi μ m Q K) ≤ Qden * V := by
      rw [bellmanPhi_telescope μ m Q K, Finset.mul_sum]
      calc ∑ k ∈ Finset.range K, 2 * Dscale * ∑ w : Fin (2 ^ k),
              ∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
                (ltQInt m Q a b : ℝ) * nodeSubProb μ m k w a * nodeSubProb μ m k w b
          ≤ ∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k), Qden *
              ∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
                f1Real m a b * nodeSubProb μ m k w a * nodeSubProb μ m k w b := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun w _ =>
              hStep (nodeSubProb μ m k w) (nodeSubProb_nonneg μ m k w)
        _ = Qden * ∑ k ∈ Finset.range K, ∑ w : Fin (2 ^ k),
              ∑ a : Fin (2 ^ (m + 1)), ∑ b : Fin (2 ^ (m + 1)),
                f1Real m a b * nodeSubProb μ m k w a * nodeSubProb μ m k w b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ ≤ Qden * V := mul_le_mul_of_nonneg_left hcost (le_of_lt hQden)
    have hphiK : bellmanPhi μ m Q K ≤ B * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2 :=
      le_trans (le_abs_self _) (bellmanPhi_abs_le μ m Q B hB hB0 K)
    have hgap : Pnum - Qden * V ≤ 2 * Dscale * B * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2 := by
      have : 2 * Dscale * bellmanPhi μ m Q K ≤
          2 * Dscale * (B * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2) :=
        mul_le_mul_of_nonneg_left hphiK (by linarith)
      linarith
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    calc (K : ℝ) * (Pnum - Qden * V)
        ≤ (K : ℝ) * (2 * Dscale * B * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2) :=
          mul_le_mul_of_nonneg_left hgap hK0
      _ = 2 * Dscale * B * ((K : ℝ) * ∑ w : Fin (2 ^ K), (cylProb μ K w) ^ 2) := by ring
      _ ≤ 2 * Dscale * B * V :=
          mul_le_mul_of_nonneg_left hdiag (by positivity)
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < Pnum - Qden * V := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * Dscale * B * V) / (Pnum - Qden * V))
  have hmul : 2 * Dscale * B * V < (K : ℝ) * (Pnum - Qden * V) :=
    (div_lt_iff₀ hpos).mp hK
  linarith [hkey K]

/-- **Unconditional exact `m = 8` directed rendezvous lower bound**:
`85002364751836433 / 20000059290125880 ≤ directedRendezvousValue`
(`≈ 4.250105638126907 > 4.250105 > 4.25010489 > 17 / 4`). -/
theorem directedRendezvousValue_ge_m8_exact :
    ENNReal.ofReal ((P_NUM_M8 : ℝ) / (Q_DEN_M8 : ℝ)) ≤ directedRendezvousValue :=
  directedRendezvousValue_ge_of_bellman 8 qIntM8
    (P_NUM_M8 : ℝ) (Q_DEN_M8 : ℝ) (D_SCALE : ℝ)
    (by norm_num [Q_DEN_M8])
    (by norm_num [D_SCALE])
    lowerCertM8_root_quadForm
    lowerCertM8_step_quadForm

/-- **Tight decimal lower bound**: `4.250105 ≤ directedRendezvousValue`. -/
theorem directedRendezvousValue_ge_4250105 :
    ENNReal.ofReal (4250105 / 1000000 : ℝ) ≤ directedRendezvousValue :=
  le_trans
    (ENNReal.ofReal_le_ofReal (by norm_num [P_NUM_M8, Q_DEN_M8]))
    directedRendezvousValue_ge_m8_exact

/-- **Disproof of Alpern's `R^s = 4.25` conjecture on the directed line**:
`17 / 4 < directedRendezvousValue`. -/
theorem directedRendezvousValue_gt_425 :
    ENNReal.ofReal (17 / 4 : ℝ) < directedRendezvousValue :=
  lt_of_lt_of_le
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num [P_NUM_M8, Q_DEN_M8]) |>.mpr
      (by norm_num [P_NUM_M8, Q_DEN_M8]))
    directedRendezvousValue_ge_m8_exact

end MainLowerBound

end MathCS.SymmetricRendezvous
