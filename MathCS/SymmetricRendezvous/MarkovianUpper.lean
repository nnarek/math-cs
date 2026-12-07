module

public import MathCS.SymmetricRendezvous.ProblemStatement
public import MathCS.SymmetricRendezvous.GridDomination
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# General `n`-Markovian Distance-Preserving Upper Bound

This file proves a general renewal upper bound for Alpern's symmetric rendezvous value `R^s`
using any finite weighted family of length-`n` grid generators that is pairwise
*distance-preserving*: whenever two oriented blocks fail to meet by time `n`, their signed
displacements at time `n` match so the signed separation remains `2`.

* `blockOutcome`, `blockM4`, `blockP4`, `IsDistancePreserving`: exact finite-horizon block
  meeting times, unmet counts, and the distance-preserving predicate.
* `blockMeasure`, `markovSeqMeasure`, `blockSeqToGrid`, `markovMixed`: the i.i.d. `n`-Markovian
  mixed strategy on `PureStrategy` built via `Measure.infinitePi`.
* `symmetricRendezvousValue_le_markov`: the renewal upper bound
  `R^s ≤ (∑_{i,j} w_i w_j m4(i, j)) / (4 D^2 - ∑_{i,j} w_i w_j p4(i, j))`.

Ported from `PALOMAR-2026-12-05-000052`
(`truth-mines/alpern-symmetric-rendezvous@2910f0374225`, `AlpernRendezvous/MarkovianUpper.lean`,
MIT License, Copyright (c) 2026 Toru Tanaka), adapted to `ProblemStatement.lean` and Lean `v4.36.0`.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

namespace MathCS.SymmetricRendezvous

section CompatDefs

/-- Cumulative integer displacement along a finite length-`n` binary step block. -/
def prefixIntPos {n : ℕ} (g : Fin n → Bool) : ℕ → ℤ
  | 0 => 0
  | t + 1 => prefixIntPos g t + if h : t < n then stepVal (g ⟨t, h⟩) else 0

private lemma disp_zero_compat (g : Path) : disp g 0 = 0 := rfl

private lemma disp_succ_compat (g : Path) (k : ℕ) :
    disp g (k + 1) = disp g k + stepVal (g k) := rfl

private lemma orientedMeetingTime_le_of_eq {δ₁ δ₂ : ℝ} {s₁ s₂ : PureStrategy} {r : NNReal}
    (h : δ₁ * s₁.pos r = 2 + δ₂ * s₂.pos r) :
    orientedMeetingTime δ₁ δ₂ s₁ s₂ ≤ (r : ℝ≥0∞) :=
  sInf_le ⟨r, rfl, h⟩

private lemma orientedMeetingTime_attained_path {σ₁ σ₂ : ℤ}
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    {p₁ p₂ : Path}
    (hfin : orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (pathToPure p₁) (pathToPure p₂) < ⊤) :
    ∃ r : NNReal,
      orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (pathToPure p₁) (pathToPure p₂) = (r : ℝ≥0∞) ∧
      (σ₁ : ℝ) * (pathToPure p₁).pos r = 2 + (σ₂ : ℝ) * (pathToPure p₂).pos r := by
  classical
  have hexO : ∃ o : Orient, o.delta1 = (σ₁ : ℝ) ∧ o.delta2 = (σ₂ : ℝ) := by
    rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
    · exact ⟨.pp, rfl, rfl⟩
    · exact ⟨.pm, rfl, rfl⟩
    · exact ⟨.mp, rfl, rfl⟩
    · exact ⟨.mm, rfl, rfl⟩
  obtain ⟨o, h1, h2⟩ := hexO
  rw [← h1, ← h2] at hfin ⊢
  rw [orientedMeetingTime_pathToPure] at hfin ⊢
  have hne : meetTime o p₁ p₂ ≠ ⊤ := by
    intro ht; rw [ht, enatToENNReal] at hfin; exact lt_irrefl _ hfin
  have hex : ∃ t : ℕ, meetsAt o p₁ p₂ t := by
    by_contra hno
    apply hne
    unfold meetTime
    have : { n : ℕ∞ | ∃ t : ℕ, n = (t : ℕ∞) ∧ meetsAt o p₁ p₂ t } = ∅ := by
      ext n; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, _, ht⟩; exact hno ⟨t, ht⟩
    rw [this, sInf_empty]
  set t₀ := Nat.find hex
  have ht₀ : meetsAt o p₁ p₂ t₀ := Nat.find_spec hex
  have hmt : meetTime o p₁ p₂ = (t₀ : ℕ∞) := by
    apply le_antisymm
    · exact sInf_le ⟨t₀, rfl, ht₀⟩
    · apply le_sInf; rintro _ ⟨t, rfl, ht⟩; exact Nat.cast_le.mpr (Nat.find_min' hex ht)
  refine ⟨(t₀ : NNReal), ?_, ?_⟩
  · simp [hmt, enatToENNReal]
  · change o.delta1 * pathPosNN p₁ (t₀ : NNReal) = 2 + o.delta2 * pathPosNN p₂ (t₀ : NNReal)
    rw [pathPosNN_natCast, pathPosNN_natCast]
    have hsep0 : (sep o p₁ p₂ t₀ : ℝ) = 0 := by exact_mod_cast ht₀
    cases o <;> simp only [Orient.delta1, Orient.delta2, sep, Int.cast_add, Int.cast_sub,
      Int.cast_ofNat] at hsep0 ⊢ <;> linarith

end CompatDefs

/-! ## Finite-Horizon Block Outcomes and Distance-Preserving Property -/

/-- Recursive helper scanning integer steps `t + 1 .. n` for the first meeting of two length-`n`
generators under signs `s₁, s₂`. Returns `(k, 0)` on a meeting at step `k ≤ n`, else `(n, 1)`. -/
def blockOutcomeAux (n : ℕ) (s₁ s₂ : ℤ) (g₁ g₂ : Fin n → Bool) (t : ℕ) : ℕ × ℕ :=
  if t < n then
    if s₁ * prefixIntPos g₁ (t + 1) = 2 + s₂ * prefixIntPos g₂ (t + 1) then
      (t + 1, 0)
    else
      blockOutcomeAux n s₁ s₂ g₁ g₂ (t + 1)
  else
    (n, 1)
termination_by n - t

/-- First integer meeting outcome for two length-`n` generators under signs `s₁, s₂`:
returns `(k, 0)` if they meet at `k ∈ {1..n}`, and `(n, 1)` if they do not meet in `{1..n}`. -/
def blockOutcome (n : ℕ) (s₁ s₂ : ℤ) (g₁ g₂ : Fin n → Bool) : ℕ × ℕ :=
  blockOutcomeAux n s₁ s₂ g₁ g₂ 0

lemma blockOutcomeAux_spec (n : ℕ) (s₁ s₂ : ℤ) (g₁ g₂ : Fin n → Bool) (t : ℕ) :
    ((blockOutcomeAux n s₁ s₂ g₁ g₂ t).2 = 0 ∧
      1 ≤ (blockOutcomeAux n s₁ s₂ g₁ g₂ t).1 ∧
      (blockOutcomeAux n s₁ s₂ g₁ g₂ t).1 ≤ n ∧
      s₁ * prefixIntPos g₁ (blockOutcomeAux n s₁ s₂ g₁ g₂ t).1 =
        2 + s₂ * prefixIntPos g₂ (blockOutcomeAux n s₁ s₂ g₁ g₂ t).1) ∨
    ((blockOutcomeAux n s₁ s₂ g₁ g₂ t).2 = 1 ∧
      (blockOutcomeAux n s₁ s₂ g₁ g₂ t).1 = n ∧
      ∀ k, t < k → k ≤ n → s₁ * prefixIntPos g₁ k ≠ 2 + s₂ * prefixIntPos g₂ k) := by
  suffices ∀ d t, n - t = d →
      ((blockOutcomeAux n s₁ s₂ g₁ g₂ t).2 = 0 ∧
        1 ≤ (blockOutcomeAux n s₁ s₂ g₁ g₂ t).1 ∧
        (blockOutcomeAux n s₁ s₂ g₁ g₂ t).1 ≤ n ∧
        s₁ * prefixIntPos g₁ (blockOutcomeAux n s₁ s₂ g₁ g₂ t).1 =
          2 + s₂ * prefixIntPos g₂ (blockOutcomeAux n s₁ s₂ g₁ g₂ t).1) ∨
      ((blockOutcomeAux n s₁ s₂ g₁ g₂ t).2 = 1 ∧
        (blockOutcomeAux n s₁ s₂ g₁ g₂ t).1 = n ∧
        ∀ k, t < k → k ≤ n → s₁ * prefixIntPos g₁ k ≠ 2 + s₂ * prefixIntPos g₂ k) by
    exact this (n - t) t rfl
  intro d
  induction d with
  | zero =>
    intro t ht
    have hge : ¬ t < n := by omega
    rw [blockOutcomeAux, ite_eq_right hge]
    right
    refine ⟨rfl, rfl, fun k hk1 hk2 => by omega⟩
  | succ d ih =>
    intro t ht
    have hlt : t < n := by omega
    rw [blockOutcomeAux, ite_eq_left hlt]
    split_ifs with hmeet
    · left
      exact ⟨rfl, by omega, by omega, hmeet⟩
    · rcases ih (t + 1) (by omega) with h0 | ⟨h1, h2, hno⟩
      · exact Or.inl h0
      · right
        refine ⟨h1, h2, fun k hk1 hk2 => ?_⟩
        by_cases hk : k = t + 1
        · subst hk; exact hmeet
        · exact hno k (by omega) hk2

lemma blockOutcome_spec (n : ℕ) (s₁ s₂ : ℤ) (g₁ g₂ : Fin n → Bool) :
    ((blockOutcome n s₁ s₂ g₁ g₂).2 = 0 ∧
      1 ≤ (blockOutcome n s₁ s₂ g₁ g₂).1 ∧
      (blockOutcome n s₁ s₂ g₁ g₂).1 ≤ n ∧
      s₁ * prefixIntPos g₁ (blockOutcome n s₁ s₂ g₁ g₂).1 =
        2 + s₂ * prefixIntPos g₂ (blockOutcome n s₁ s₂ g₁ g₂).1) ∨
    ((blockOutcome n s₁ s₂ g₁ g₂).2 = 1 ∧
      (blockOutcome n s₁ s₂ g₁ g₂).1 = n ∧
      ∀ k, 1 ≤ k → k ≤ n → s₁ * prefixIntPos g₁ k ≠ 2 + s₂ * prefixIntPos g₂ k) := by
  unfold blockOutcome
  rcases blockOutcomeAux_spec n s₁ s₂ g₁ g₂ 0 with h | ⟨h1, h2, hno⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, fun k hk1 hk2 => hno k (by omega) hk2⟩

lemma blockOutcomeAux_swap (n : ℕ) (s₁ s₂ : ℤ) (g₁ g₂ : Fin n → Bool) (t : ℕ) :
    blockOutcomeAux n s₁ s₂ g₂ g₁ t = blockOutcomeAux n (-s₂) (-s₁) g₁ g₂ t := by
  suffices ∀ d t, n - t = d →
      blockOutcomeAux n s₁ s₂ g₂ g₁ t = blockOutcomeAux n (-s₂) (-s₁) g₁ g₂ t from
    this (n - t) t rfl
  intro d
  induction d with
  | zero =>
    intro t ht
    have hge : ¬ t < n := by omega
    conv_lhs => rw [blockOutcomeAux]
    conv_rhs => rw [blockOutcomeAux]
    rw [ite_eq_right hge, ite_eq_right hge]
  | succ d ih =>
    intro t ht
    have hlt : t < n := by omega
    conv_lhs => rw [blockOutcomeAux]
    conv_rhs => rw [blockOutcomeAux]
    rw [ite_eq_left hlt, ite_eq_left hlt]
    have hiff : (s₁ * prefixIntPos g₂ (t + 1) = 2 + s₂ * prefixIntPos g₁ (t + 1)) ↔
        ((-s₂) * prefixIntPos g₁ (t + 1) = 2 + (-s₁) * prefixIntPos g₂ (t + 1)) := by
      constructor <;> intro h <;> linarith
    by_cases hm : s₁ * prefixIntPos g₂ (t + 1) = 2 + s₂ * prefixIntPos g₁ (t + 1)
    · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hiff.mpr h))]
      exact ih (t + 1) (by omega)

lemma blockOutcome_swap (n : ℕ) (s₁ s₂ : ℤ) (g₁ g₂ : Fin n → Bool) :
    blockOutcome n s₁ s₂ g₂ g₁ = blockOutcome n (-s₂) (-s₁) g₁ g₂ :=
  blockOutcomeAux_swap n s₁ s₂ g₁ g₂ 0

/-- Sum of capped first meeting times across the 4 orientations `(1,1), (-1,-1), (1,-1), (-1,1)`. -/
def blockM4 (n : ℕ) (g₁ g₂ : Fin n → Bool) : ℕ :=
  (blockOutcome n 1 1 g₁ g₂).1 + (blockOutcome n (-1) (-1) g₁ g₂).1 +
  (blockOutcome n 1 (-1) g₁ g₂).1 + (blockOutcome n (-1) 1 g₁ g₂).1

/-- Count of orientations among `(1,1), (-1,-1), (1,-1), (-1,1)` in which `g₁, g₂` fail to meet
within `n` steps. -/
def blockP4 (n : ℕ) (g₁ g₂ : Fin n → Bool) : ℕ :=
  (blockOutcome n 1 1 g₁ g₂).2 + (blockOutcome n (-1) (-1) g₁ g₂).2 +
  (blockOutcome n 1 (-1) g₁ g₂).2 + (blockOutcome n (-1) 1 g₁ g₂).2

lemma blockM4_comm (n : ℕ) (g₁ g₂ : Fin n → Bool) :
    blockM4 n g₁ g₂ = blockM4 n g₂ g₁ := by
  unfold blockM4
  rw [blockOutcome_swap n 1 1 g₁ g₂, blockOutcome_swap n (-1) (-1) g₁ g₂,
    blockOutcome_swap n 1 (-1) g₁ g₂, blockOutcome_swap n (-1) 1 g₁ g₂]
  norm_num
  omega

lemma blockP4_comm (n : ℕ) (g₁ g₂ : Fin n → Bool) :
    blockP4 n g₁ g₂ = blockP4 n g₂ g₁ := by
  unfold blockP4
  rw [blockOutcome_swap n 1 1 g₁ g₂, blockOutcome_swap n (-1) (-1) g₁ g₂,
    blockOutcome_swap n 1 (-1) g₁ g₂, blockOutcome_swap n (-1) 1 g₁ g₂]
  norm_num
  omega

/-- Distance-preserving property for a pair of length-`n` generators: in every orientation
`(s₁, s₂) ∈ {±1}²` where they fail to meet by step `n`, their signed end positions coincide
(`s₁ * P₁(n) = s₂ * P₂(n)`), preserving the signed separation `2`. -/
def IsDistancePreserving (n : ℕ) (g₁ g₂ : Fin n → Bool) : Prop :=
  ∀ s₁ s₂ : ℤ, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
    (blockOutcome n s₁ s₂ g₁ g₂).2 = 1 →
    s₁ * prefixIntPos g₁ n = s₂ * prefixIntPos g₂ n

lemma IsDistancePreserving.symm {n : ℕ} {g₁ g₂ : Fin n → Bool}
    (h : IsDistancePreserving n g₁ g₂) : IsDistancePreserving n g₂ g₁ := by
  intro s₁ s₂ hs₁ hs₂ hunmet
  rw [blockOutcome_swap] at hunmet
  have h1 : -s₂ = 1 ∨ -s₂ = -1 := by rcases hs₂ with rfl | rfl <;> omega
  have h2 : -s₁ = 1 ∨ -s₁ = -1 := by rcases hs₁ with rfl | rfl <;> omega
  have heq := h (-s₂) (-s₁) h1 h2 hunmet
  linarith

/-! ## `n`-Markovian Strategy Construction via `Measure.infinitePi` -/

/-- Prepend one sample to an infinite sequence. -/
def seqCons {α : Type*} (p : α × (ℕ → α)) : ℕ → α
  | 0 => p.1
  | r + 1 => p.2 r

lemma measurable_seqCons {α : Type*} [MeasurableSpace α] :
    Measurable (seqCons (α := α)) := by
  refine Measurable.of_eval fun r => ?_
  cases r with
  | zero => exact measurable_fst
  | succ r => exact (measurable_pi_apply r).comp measurable_snd

/-- Head-tail factorization of the i.i.d. infinite product measure `Measure.infinitePi`. -/
lemma map_seqCons_infinitePi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] :
    (ν.prod (Measure.infinitePi (fun _ : ℕ => ν))).map seqCons =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_seqCons (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  let A : Set α := if 0 ∈ s then t 0 else Set.univ
  let B : Set (ℕ → α) := (s' : Set ℕ).pi (fun r => t (r + 1))
  have hpre : seqCons ⁻¹' ((s : Set ℕ).pi t) = A ×ˢ B := by
    ext ⟨a, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, A, B, s',
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun r hr => h (r + 1) hr⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨ha, hω⟩ i hi
      cases i with
      | zero => simpa [seqCons, hi] using ha
      | succ r => exact hω r hi
  rw [hpre, Measure.prod_prod]
  rw [Measure.infinitePi_pi _ (fun r _ => ht (r + 1))]
  by_cases h0 : 0 ∈ s
  · have hA : ν A = ν (t 0) := by simp [A, h0]
    have herase : s.erase 0 = s'.image Nat.succ := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_image, s', Finset.mem_preimage]
      constructor
      · rintro ⟨hi0, his⟩
        cases i with
        | zero => exact absurd rfl hi0
        | succ r => exact ⟨r, his, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨Nat.succ_ne_zero r, hr⟩
    rw [hA, ← Finset.prod_image (f := fun i => ν (t i))
      (fun _ _ _ _ h => Nat.succ_injective h), ← herase,
      Finset.mul_prod_erase s (fun i => ν (t i)) h0]
  · have hA : ν A = 1 := by simp [A, h0]
    have hs_eq : s = s'.image Nat.succ := by
      ext i
      simp only [Finset.mem_image, s', Finset.mem_preimage]
      constructor
      · intro his
        cases i with
        | zero => exact absurd his h0
        | succ r => exact ⟨r, his, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact hr
    rw [hA, one_mul, ← Finset.prod_image (f := fun i => ν (t i))
      (fun _ _ _ _ h => Nat.succ_injective h), ← hs_eq]

/-- Single-block measure on `Fin K × Bool`, assigning weight `w_i / (2 * ∑_k w_k)` to `(i, b)`. -/
noncomputable def blockMeasure {K : ℕ} (w : Fin K → ℕ) : Measure (Fin K × Bool) :=
  let D : ℕ := ∑ i : Fin K, w i
  ∑ i : Fin K, ∑ b : Bool, ((w i : ℝ≥0∞) / ((2 * D : ℕ) : ℝ≥0∞)) • Measure.dirac (i, b)

lemma isProbabilityMeasure_blockMeasure {K : ℕ} (w : Fin K → ℕ) (hD : 0 < ∑ i : Fin K, w i) :
    IsProbabilityMeasure (blockMeasure w) := by
  refine ⟨?_⟩
  set D : ℕ := ∑ i : Fin K, w i
  have h2D_ne0 : ((2 * D : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show 2 * D ≠ 0 by omega)
  have h2D_top : ((2 * D : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have heval : (blockMeasure w) Set.univ =
      ∑ i : Fin K, ((w i : ℝ≥0∞) / ((2 * D : ℕ) : ℝ≥0∞) + (w i : ℝ≥0∞) / ((2 * D : ℕ) : ℝ≥0∞)) := by
    change (∑ i : Fin K, ∑ b : Bool,
      ((w i : ℝ≥0∞) / ((2 * D : ℕ) : ℝ≥0∞)) • Measure.dirac (i, b)) Set.univ = _
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Fintype.sum_bool, Measure.coe_add,
      Pi.add_apply, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [heval]
  have hsum : ∑ i : Fin K,
      ((w i : ℝ≥0∞) / ((2 * D : ℕ) : ℝ≥0∞) + (w i : ℝ≥0∞) / ((2 * D : ℕ) : ℝ≥0∞)) =
      ((∑ i : Fin K, (w i + w i) : ℕ) : ℝ≥0∞) / ((2 * D : ℕ) : ℝ≥0∞) := by
    calc ∑ i : Fin K,
          ((w i : ℝ≥0∞) / ((2 * D : ℕ) : ℝ≥0∞) + (w i : ℝ≥0∞) / ((2 * D : ℕ) : ℝ≥0∞))
        = ∑ i : Fin K, ((w i : ℝ≥0∞) + (w i : ℝ≥0∞)) / ((2 * D : ℕ) : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun i _ => ENNReal.add_div.symm
      _ = (∑ i : Fin K, ((w i : ℝ≥0∞) + (w i : ℝ≥0∞))) / ((2 * D : ℕ) : ℝ≥0∞) := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
      _ = ((∑ i : Fin K, (w i + w i) : ℕ) : ℝ≥0∞) / ((2 * D : ℕ) : ℝ≥0∞) := by
            congr 1; simp
  rw [hsum]
  have hnum : (∑ i : Fin K, (w i + w i)) = 2 * D := by
    rw [Finset.sum_add_distrib, two_mul]
  rw [hnum]
  exact ENNReal.div_self h2D_ne0 h2D_top

lemma lintegral_blockMeasure {K : ℕ} (w : Fin K → ℕ) (f : Fin K × Bool → ℝ≥0∞) :
    ∫⁻ a, f a ∂(blockMeasure w) =
      ∑ i : Fin K, ∑ b : Bool,
        ((w i : ℝ≥0∞) / ((2 * ∑ k : Fin K, w k : ℕ) : ℝ≥0∞)) * f (i, b) := by
  unfold blockMeasure
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac' _ (measurable_of_countable f)]

/-- Infinite i.i.d. measure on block sequences `ℕ → Fin K × Bool`. -/
noncomputable def markovSeqMeasure {K : ℕ} (w : Fin K → ℕ) (hD : 0 < ∑ i : Fin K, w i) :
    Measure (ℕ → Fin K × Bool) :=
  haveI : IsProbabilityMeasure (blockMeasure w) := isProbabilityMeasure_blockMeasure w hD
  Measure.infinitePi (fun _ : ℕ => blockMeasure w)

lemma isProbabilityMeasure_markovSeqMeasure {K : ℕ} (w : Fin K → ℕ)
    (hD : 0 < ∑ i : Fin K, w i) :
    IsProbabilityMeasure (markovSeqMeasure w hD) := by
  have : IsProbabilityMeasure (blockMeasure w) := isProbabilityMeasure_blockMeasure w hD
  unfold markovSeqMeasure
  infer_instance

/-- Concatenate an infinite sequence of oriented length-`n` blocks into an infinite `Path`. -/
def blockSeqToGrid {K : ℕ} (n : ℕ) (hn : 0 < n) (gens : Fin K → Fin n → Bool)
    (ω : ℕ → Fin K × Bool) : Path :=
  fun t =>
    let blk := ω (t / n)
    let step := gens blk.1 ⟨t % n, Nat.mod_lt t hn⟩
    if blk.2 then step else !step

lemma measurable_blockSeqToGrid {K : ℕ} (n : ℕ) (hn : 0 < n) (gens : Fin K → Fin n → Bool) :
    Measurable (blockSeqToGrid n hn gens) := by
  refine Measurable.of_eval fun t => ?_
  let f : Fin K × Bool → Bool := fun blk =>
    let step := gens blk.1 ⟨t % n, Nat.mod_lt t hn⟩
    if blk.2 then step else !step
  exact (measurable_of_countable f).comp (measurable_pi_apply (t / n))

/-- The `n`-Markovian mixed strategy on `PureStrategy` generated by `(gens, w)`. -/
noncomputable def markovMixed {K : ℕ} (n : ℕ) (hn : 0 < n)
    (gens : Fin K → Fin n → Bool) (w : Fin K → ℕ) (hD : 0 < ∑ i : Fin K, w i) :
    MixedStrategy where
  measure := (markovSeqMeasure w hD).map (pathToPure ∘ blockSeqToGrid n hn gens)
  isProb := by
    haveI := isProbabilityMeasure_markovSeqMeasure w hD
    exact Measure.isProbabilityMeasure_map
      (measurable_pathToPure.comp (measurable_blockSeqToGrid n hn gens)).aemeasurable

/-! ## Prefix and Shift Identities for Concatenated Blocks -/

private lemma stepVal_cond_flip (b g : Bool) :
    stepVal (if b then g else !g) = stepVal b * stepVal g := by
  cases b <;> cases g <;> rfl

lemma disp_blockSeqToGrid_le {K : ℕ} (n : ℕ) (hn : 0 < n)
    (gens : Fin K → Fin n → Bool) (i : Fin K) (b : Bool) (ω' : ℕ → Fin K × Bool)
    {m : ℕ} (hm : m ≤ n) :
    disp (blockSeqToGrid n hn gens (seqCons ((i, b), ω'))) m =
      stepVal b * prefixIntPos (gens i) m := by
  induction m with
  | zero => simp [prefixIntPos]
  | succ m ih =>
    have hlt : m < n := by omega
    rw [disp_succ_compat, prefixIntPos, dite_eq_left hlt, ih (by omega), mul_add]
    congr 1
    simp only [blockSeqToGrid, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, seqCons]
    exact stepVal_cond_flip b (gens i ⟨m, hlt⟩)

lemma blockSeqToGrid_shift {K : ℕ} (n : ℕ) (hn : 0 < n)
    (gens : Fin K → Fin n → Bool) (a : Fin K × Bool) (ω' : ℕ → Fin K × Bool) (u : ℕ) :
    blockSeqToGrid n hn gens (seqCons (a, ω')) (n + u) =
      blockSeqToGrid n hn gens ω' u := by
  unfold blockSeqToGrid
  have hdiv : (n + u) / n = u / n + 1 := by
    rw [Nat.add_comm, Nat.add_div_right u hn]
  have hmod : (n + u) % n = u % n := by
    rw [Nat.add_comm, Nat.add_mod_right u n]
  simp only [hdiv, hmod, seqCons]

private lemma disp_shift {G G' : Path} {n : ℕ} (hshift : ∀ u, G (n + u) = G' u)
    (k : ℕ) :
    disp G (n + k) = disp G n + disp G' k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, disp_succ_compat, disp_succ_compat, ih, hshift k, add_assoc]

private lemma pathPosNN_shift {G G' : Path} {n : ℕ} (hshift : ∀ u, G (n + u) = G' u)
    (r : NNReal) :
    pathPosNN G ((n : NNReal) + r) = (disp G n : ℝ) + pathPosNN G' r := by
  dsimp only [pathPosNN]
  have hfl : ⌊(((n : NNReal) + r : NNReal) : ℝ)⌋₊ = n + ⌊(r : ℝ)⌋₊ := by
    rw [NNReal.coe_add, NNReal.coe_natCast,
      Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg n) r.coe_nonneg)]
    push_cast
    exact ⟨add_le_add le_rfl (Nat.floor_le r.coe_nonneg), by
      linarith [Nat.lt_floor_add_one (r : ℝ)]⟩
  rw [hfl, disp_shift hshift, hshift]
  push_cast
  ring

/-! ## Renewal Inequality via Truncated Meeting Time -/

/-- Meeting time truncated at `k` blocks (time `k * n`). -/
noncomputable def truncMeet (n : ℕ) (s₁ s₂ : ℝ) (k : ℕ) (p₁ p₂ : PureStrategy) : ℝ≥0∞ :=
  min (orientedMeetingTime s₁ s₂ p₁ p₂) ((k * n : ℕ) : ℝ≥0∞)

lemma measurable_truncMeet (n : ℕ) {s₁ s₂ : ℝ} (h₁ : |s₁| ≤ 1) (h₂ : |s₂| ≤ 1) (k : ℕ) :
    Measurable (fun p : PureStrategy × PureStrategy => truncMeet n s₁ s₂ k p.1 p.2) :=
  (measurable_orientedMeetingTime h₁ h₂).min measurable_const

lemma monotone_truncMeet (n : ℕ) (s₁ s₂ : ℝ) :
    Monotone (fun k (p : PureStrategy × PureStrategy) => truncMeet n s₁ s₂ k p.1 p.2) := by
  intro k₁ k₂ hle p
  exact min_le_min le_rfl (by exact_mod_cast Nat.mul_le_mul_right n hle)

lemma iSup_truncMeet {n : ℕ} (hn : 0 < n) (s₁ s₂ : ℝ) (p₁ p₂ : PureStrategy) :
    (⨆ k : ℕ, truncMeet n s₁ s₂ k p₁ p₂) = orientedMeetingTime s₁ s₂ p₁ p₂ := by
  set x := orientedMeetingTime s₁ s₂ p₁ p₂
  refine le_antisymm (iSup_le fun k => min_le_left _ _) ?_
  by_cases hx : x = ⊤
  · rw [hx]
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt c.toNNReal
    have hcm : c < ((m * n : ℕ) : ℝ≥0∞) := by
      have hc_eq : c = (c.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hc.ne).symm
      rw [hc_eq]
      have hm_le : (m : NNReal) ≤ ((m * n : ℕ) : NNReal) := by
        exact_mod_cast Nat.le_mul_of_pos_right m hn
      exact ENNReal.coe_lt_coe.mpr (lt_of_lt_of_le hm hm_le)
    refine lt_of_lt_of_le hcm ?_
    calc ((m * n : ℕ) : ℝ≥0∞)
        = truncMeet n s₁ s₂ m p₁ p₂ := by simp [truncMeet, x, hx]
      _ ≤ ⨆ k : ℕ, truncMeet n s₁ s₂ k p₁ p₂ := le_iSup (fun k => truncMeet n s₁ s₂ k p₁ p₂) m
  · obtain ⟨m, hm⟩ := exists_nat_ge x.toNNReal
    have hxm : x ≤ ((m * n : ℕ) : ℝ≥0∞) := by
      have hx_eq : x = (x.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hx).symm
      rw [hx_eq]
      have hm_le : (m : NNReal) ≤ ((m * n : ℕ) : NNReal) := by
        exact_mod_cast Nat.le_mul_of_pos_right m hn
      exact ENNReal.coe_le_coe.mpr (le_trans hm hm_le)
    calc x = min x ((m * n : ℕ) : ℝ≥0∞) := (min_eq_left hxm).symm
      _ = truncMeet n s₁ s₂ m p₁ p₂ := rfl
      _ ≤ ⨆ k : ℕ, truncMeet n s₁ s₂ k p₁ p₂ := le_iSup (fun k => truncMeet n s₁ s₂ k p₁ p₂) m

private lemma truncMeet_succ_le_block {K n : ℕ} (hn : 0 < n)
    (gens : Fin K → Fin n → Bool) {i j : Fin K} (hdp : IsDistancePreserving n (gens i) (gens j))
    {σ₁ σ₂ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    (b₁ b₂ : Bool) (k : ℕ) (ω₁' ω₂' : ℕ → Fin K × Bool) :
    let path : (ℕ → Fin K × Bool) → PureStrategy :=
      fun ω => pathToPure (blockSeqToGrid n hn gens ω)
    let δ₁ : ℤ := σ₁ * stepVal b₁
    let δ₂ : ℤ := σ₂ * stepVal b₂
    truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) (k + 1)
        (path (seqCons ((i, b₁), ω₁'))) (path (seqCons ((j, b₂), ω₂'))) ≤
      ((blockOutcome n δ₁ δ₂ (gens i) (gens j)).1 : ℝ≥0∞) +
      ((blockOutcome n δ₁ δ₂ (gens i) (gens j)).2 : ℝ≥0∞) *
        truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) k (path ω₁') (path ω₂') := by
  intro path δ₁ δ₂
  set G₁ := blockSeqToGrid n hn gens (seqCons ((i, b₁), ω₁'))
  set G₂ := blockSeqToGrid n hn gens (seqCons ((j, b₂), ω₂'))
  set G₁' := blockSeqToGrid n hn gens ω₁'
  set G₂' := blockSeqToGrid n hn gens ω₂'
  have hδ₁ : δ₁ = 1 ∨ δ₁ = -1 := by
    dsimp [δ₁]; rcases hσ₁ with rfl | rfl <;> cases b₁ <;> simp [stepVal]
  have hδ₂ : δ₂ = 1 ∨ δ₂ = -1 := by
    dsimp [δ₂]; rcases hσ₂ with rfl | rfl <;> cases b₂ <;> simp [stepVal]
  rcases blockOutcome_spec n δ₁ δ₂ (gens i) (gens j) with
    ⟨h2, _, h1_le, hmeet⟩ | ⟨h2, h1, _⟩
  · rw [h2]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    set t := (blockOutcome n δ₁ δ₂ (gens i) (gens j)).1
    have hp1 := disp_blockSeqToGrid_le n hn gens i b₁ ω₁' h1_le
    have hp2 := disp_blockSeqToGrid_le n hn gens j b₂ ω₂' h1_le
    have hpos_eq : (σ₁ : ℝ) * (pathToPure G₁).pos (t : NNReal) =
        2 + (σ₂ : ℝ) * (pathToPure G₂).pos (t : NNReal) := by
      change (σ₁ : ℝ) * pathPosNN G₁ (t : NNReal) = 2 + (σ₂ : ℝ) * pathPosNN G₂ (t : NNReal)
      rw [pathPosNN_natCast, pathPosNN_natCast]
      have hint : σ₁ * disp G₁ t = 2 + σ₂ * disp G₂ t := by
        rw [hp1, hp2, ← mul_assoc, ← mul_assoc]
        exact hmeet
      exact_mod_cast hint
    have hTle : orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (pathToPure G₁) (pathToPure G₂) ≤
        (t : ℝ≥0∞) := by
      simpa using orientedMeetingTime_le_of_eq hpos_eq
    exact le_trans (min_le_left _ _) hTle
  · rw [h1, h2]
    simp only [Nat.cast_one, one_mul]
    have hdp_eq : δ₁ * prefixIntPos (gens i) n = δ₂ * prefixIntPos (gens j) n :=
      hdp δ₁ δ₂ hδ₁ hδ₂ h2
    have hG_end : σ₁ * disp G₁ n = σ₂ * disp G₂ n := by
      rw [disp_blockSeqToGrid_le n hn gens i b₁ ω₁' le_rfl,
        disp_blockSeqToGrid_le n hn gens j b₂ ω₂' le_rfl,
        ← mul_assoc, ← mul_assoc]
      exact hdp_eq
    have hTle : orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (pathToPure G₁) (pathToPure G₂) ≤
        (n : ℝ≥0∞) + orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (pathToPure G₁') (pathToPure G₂') := by
      by_cases htop : orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (pathToPure G₁') (pathToPure G₂') = ⊤
      · rw [htop, add_top]; exact le_top
      · obtain ⟨r, hr_eq, hr_meet⟩ := orientedMeetingTime_attained_path hσ₁ hσ₂ (lt_top_iff_ne_top.mpr htop)
        rw [hr_eq]
        have hs1 : ∀ u, G₁ (n + u) = G₁' u := blockSeqToGrid_shift n hn gens (i, b₁) ω₁'
        have hs2 : ∀ u, G₂ (n + u) = G₂' u := blockSeqToGrid_shift n hn gens (j, b₂) ω₂'
        have hmeet_nr : (σ₁ : ℝ) * (pathToPure G₁).pos ((n : NNReal) + r) =
            2 + (σ₂ : ℝ) * (pathToPure G₂).pos ((n : NNReal) + r) := by
          change (σ₁ : ℝ) * pathPosNN G₁ ((n : NNReal) + r) =
            2 + (σ₂ : ℝ) * pathPosNN G₂ ((n : NNReal) + r)
          rw [pathPosNN_shift hs1 r, pathPosNN_shift hs2 r]
          have hG_end_real : (σ₁ : ℝ) * (disp G₁ n : ℝ) =
              (σ₂ : ℝ) * (disp G₂ n : ℝ) := by exact_mod_cast hG_end
          change (σ₁ : ℝ) * pathPosNN G₁' r = 2 + (σ₂ : ℝ) * pathPosNN G₂' r at hr_meet
          linarith
        have hle := orientedMeetingTime_le_of_eq hmeet_nr
        simpa [ENNReal.coe_add] using hle
    have hkn : (((k + 1) * n : ℕ) : ℝ≥0∞) = (n : ℝ≥0∞) + ((k * n : ℕ) : ℝ≥0∞) := by
      rw [Nat.add_mul, one_mul, add_comm, Nat.cast_add]
    calc truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) (k + 1) (pathToPure G₁) (pathToPure G₂)
        = min (orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (pathToPure G₁) (pathToPure G₂))
            ((n : ℝ≥0∞) + ((k * n : ℕ) : ℝ≥0∞)) := by simp [truncMeet, hkn]
      _ ≤ min ((n : ℝ≥0∞) + orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (pathToPure G₁') (pathToPure G₂'))
            ((n : ℝ≥0∞) + ((k * n : ℕ) : ℝ≥0∞)) := min_le_min hTle le_rfl
      _ = (n : ℝ≥0∞) + truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) k (pathToPure G₁') (pathToPure G₂') := by
            rw [← add_min]; rfl

private lemma sum_bool_blockOutcome_fst (n : ℕ) (g₁ g₂ : Fin n → Bool)
    {σ₁ σ₂ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
      ((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) g₁ g₂).1 : ℝ≥0∞)) =
      (blockM4 n g₁ g₂ : ℝ≥0∞) := by
  unfold blockM4
  rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;>
    simp [stepVal] <;> ring

private lemma sum_bool_blockOutcome_snd (n : ℕ) (g₁ g₂ : Fin n → Bool)
    {σ₁ σ₂ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
      ((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) g₁ g₂).2 : ℝ≥0∞)) =
      (blockP4 n g₁ g₂ : ℝ≥0∞) := by
  unfold blockP4
  rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;>
    simp [stepVal] <;> ring

private lemma lintegral_prod_infinitePi_step {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    {F : (ℕ → α) × (ℕ → α) → ℝ≥0∞} (hF : Measurable F) :
    let π := Measure.infinitePi (fun _ : ℕ => ν)
    ∫⁻ p, F p ∂(π.prod π) =
      ∫⁻ a₁, ∫⁻ a₂, (∫⁻ p, F (seqCons (a₁, p.1), seqCons (a₂, p.2)) ∂(π.prod π)) ∂ν ∂ν := by
  intro π
  have hcons : (ν.prod π).map seqCons = π := map_seqCons_infinitePi ν
  have hF_eval : ∀ ω₁, Measurable (fun ω₂ => F (ω₁, ω₂)) := fun ω₁ =>
    hF.comp (measurable_const.prodMk measurable_id)
  have hstep1 : Measurable (fun ω₁ => ∫⁻ ω₂, F (ω₁, ω₂) ∂π) :=
    hF.lintegral_prod_right'
  rw [lintegral_prod _ hF.aemeasurable]
  calc ∫⁻ ω₁, (∫⁻ ω₂, F (ω₁, ω₂) ∂π) ∂π
      = ∫⁻ ω₁, (∫⁻ ω₂, F (ω₁, ω₂) ∂π) ∂((ν.prod π).map seqCons) := by rw [hcons]
    _ = ∫⁻ q₁, (∫⁻ ω₂, F (seqCons q₁, ω₂) ∂π) ∂(ν.prod π) :=
        lintegral_map hstep1 measurable_seqCons
    _ = ∫⁻ a₁, ∫⁻ ω₁, (∫⁻ ω₂, F (seqCons (a₁, ω₁), ω₂) ∂π) ∂π ∂ν :=
        lintegral_prod _ (hstep1.comp measurable_seqCons).aemeasurable
    _ = ∫⁻ a₁, ∫⁻ ω₁, (∫⁻ a₂, ∫⁻ ω₂, F (seqCons (a₁, ω₁), seqCons (a₂, ω₂)) ∂π ∂ν) ∂π ∂ν := by
        refine lintegral_congr fun a₁ => lintegral_congr fun ω₁ => ?_
        calc ∫⁻ ω₂, F (seqCons (a₁, ω₁), ω₂) ∂π
            = ∫⁻ ω₂, F (seqCons (a₁, ω₁), ω₂) ∂((ν.prod π).map seqCons) := by rw [hcons]
          _ = ∫⁻ q₂, F (seqCons (a₁, ω₁), seqCons q₂) ∂(ν.prod π) :=
              lintegral_map (hF_eval (seqCons (a₁, ω₁))) measurable_seqCons
          _ = ∫⁻ a₂, ∫⁻ ω₂, F (seqCons (a₁, ω₁), seqCons (a₂, ω₂)) ∂π ∂ν :=
              lintegral_prod _ ((hF_eval (seqCons (a₁, ω₁))).comp measurable_seqCons).aemeasurable
    _ = ∫⁻ a₁, ∫⁻ a₂, (∫⁻ ω₁, ∫⁻ ω₂, F (seqCons (a₁, ω₁), seqCons (a₂, ω₂)) ∂π ∂π) ∂ν ∂ν := by
        refine lintegral_congr fun a₁ => ?_
        have hm_swap : Measurable (fun p : (ℕ → α) × α =>
            ∫⁻ ω₂, F (seqCons (a₁, p.1), seqCons (p.2, ω₂)) ∂π) := by
          have hm3 : Measurable (fun q : ((ℕ → α) × α) × (ℕ → α) =>
              F (seqCons (a₁, q.1.1), seqCons (q.1.2, q.2))) :=
            hF.comp
              ((measurable_seqCons.comp
                  (measurable_const.prodMk (measurable_fst.comp measurable_fst))).prodMk
                (measurable_seqCons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
          exact hm3.lintegral_prod_right'
        exact lintegral_lintegral_swap hm_swap.aemeasurable
    _ = ∫⁻ a₁, ∫⁻ a₂, (∫⁻ p, F (seqCons (a₁, p.1), seqCons (a₂, p.2)) ∂(π.prod π)) ∂ν ∂ν := by
        refine lintegral_congr fun a₁ => lintegral_congr fun a₂ => ?_
        have hm_tail : Measurable (fun p : (ℕ → α) × (ℕ → α) =>
            F (seqCons (a₁, p.1), seqCons (a₂, p.2))) :=
          hF.comp
            ((measurable_seqCons.comp (measurable_const.prodMk measurable_fst)).prodMk
              (measurable_seqCons.comp (measurable_const.prodMk measurable_snd)))
        exact (lintegral_prod _ hm_tail.aemeasurable).symm

/-- One-step renewal recurrence for the truncated meeting time of an `n`-Markovian
distance-preserving family of generators. -/
private lemma lintegral_truncMeet_markov_rec {K n : ℕ} (hn : 0 < n)
    (gens : Fin K → Fin n → Bool) (w : Fin K → ℕ)
    (hD : 0 < ∑ i : Fin K, w i)
    (hdp : ∀ i j : Fin K, IsDistancePreserving n (gens i) (gens j))
    {σ₁ σ₂ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) (k : ℕ) :
    let π := markovSeqMeasure w hD
    let path : (ℕ → Fin K × Bool) → PureStrategy :=
      fun ω => pathToPure (blockSeqToGrid n hn gens ω)
    let D := ∑ i : Fin K, w i
    let numM := ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockM4 n (gens i) (gens j)
    let numP := ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockP4 n (gens i) (gens j)
    let Q : ℕ := 4 * D ^ 2
    ∫⁻ p, truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) (k + 1) (path p.1) (path p.2) ∂(π.prod π) ≤
      (numM : ℝ≥0∞) / (Q : ℝ≥0∞) +
        ((numP : ℝ≥0∞) / (Q : ℝ≥0∞)) *
          ∫⁻ p, truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) k (path p.1) (path p.2) ∂(π.prod π) := by
  intro π path D numM numP Q
  have hν : IsProbabilityMeasure (blockMeasure w) := isProbabilityMeasure_blockMeasure w hD
  have hπ : IsProbabilityMeasure π := isProbabilityMeasure_markovSeqMeasure w hD
  have hpath : Measurable path := measurable_pathToPure.comp (measurable_blockSeqToGrid n hn gens)
  have hpath2 : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
      (path p.1, path p.2)) :=
    (hpath.comp measurable_fst).prodMk (hpath.comp measurable_snd)
  let Ek : ℝ≥0∞ := ∫⁻ p, truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) k (path p.1) (path p.2) ∂(π.prod π)
  have hFk : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
      truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) (k + 1) (path p.1) (path p.2)) :=
    (measurable_truncMeet n (by rcases hσ₁ with rfl | rfl <;> norm_num) (by rcases hσ₂ with rfl | rfl <;> norm_num) (k + 1)).comp hpath2
  have hFk0 : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
      truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) k (path p.1) (path p.2)) :=
    (measurable_truncMeet n (by rcases hσ₁ with rfl | rfl <;> norm_num) (by rcases hσ₂ with rfl | rfl <;> norm_num) k).comp hpath2
  change ∫⁻ p, truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) (k + 1) (path p.1) (path p.2)
    ∂((Measure.infinitePi (fun _ : ℕ => blockMeasure w)).prod
      (Measure.infinitePi (fun _ : ℕ => blockMeasure w))) ≤ _
  rw [lintegral_prod_infinitePi_step (blockMeasure w) hFk]
  have hinner_le : ∀ a₁ a₂ : Fin K × Bool,
      ∫⁻ p, truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) (k + 1)
        (path (seqCons (a₁, p.1))) (path (seqCons (a₂, p.2))) ∂(π.prod π) ≤
      ((blockOutcome n (σ₁ * stepVal a₁.2) (σ₂ * stepVal a₂.2) (gens a₁.1) (gens a₂.1)).1 : ℝ≥0∞) +
      ((blockOutcome n (σ₁ * stepVal a₁.2) (σ₂ * stepVal a₂.2) (gens a₁.1) (gens a₂.1)).2 : ℝ≥0∞) *
        Ek := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩
    calc ∫⁻ p, truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) (k + 1)
          (path (seqCons ((i, b₁), p.1))) (path (seqCons ((j, b₂), p.2))) ∂(π.prod π)
        ≤ ∫⁻ p, (((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).1 : ℝ≥0∞) +
            ((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).2 : ℝ≥0∞) *
              truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) k (path p.1) (path p.2)) ∂(π.prod π) :=
          lintegral_mono fun p =>
            truncMeet_succ_le_block hn gens (hdp i j) hσ₁ hσ₂ b₁ b₂ k p.1 p.2
      _ = ((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).1 : ℝ≥0∞) +
          ((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).2 : ℝ≥0∞) *
            Ek := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hFk0]
  have hmono :
      ∫⁻ a₁, ∫⁻ a₂, (∫⁻ p, truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) (k + 1)
        (path (seqCons (a₁, p.1))) (path (seqCons (a₂, p.2))) ∂(π.prod π))
        ∂(blockMeasure w) ∂(blockMeasure w) ≤
      ∫⁻ a₁, ∫⁻ a₂,
        (((blockOutcome n (σ₁ * stepVal a₁.2) (σ₂ * stepVal a₂.2) (gens a₁.1) (gens a₂.1)).1 : ℝ≥0∞) +
         ((blockOutcome n (σ₁ * stepVal a₁.2) (σ₂ * stepVal a₂.2) (gens a₁.1) (gens a₂.1)).2 : ℝ≥0∞) *
          Ek)
        ∂(blockMeasure w) ∂(blockMeasure w) :=
    lintegral_mono fun a₁ => lintegral_mono fun a₂ => hinner_le a₁ a₂
  refine le_trans hmono ?_
  simp_rw [lintegral_blockMeasure]
  set D2 : ℕ := 2 * D
  have hdenom : (D2 : ℝ≥0∞) * (D2 : ℝ≥0∞) = (Q : ℝ≥0∞) := by
    have : D2 * D2 = Q := by dsimp [D2, Q]; ring
    exact_mod_cast this
  have hcoeff : ∀ i j : Fin K,
      ((w i : ℝ≥0∞) / (D2 : ℝ≥0∞)) * ((w j : ℝ≥0∞) / (D2 : ℝ≥0∞)) =
        ((w i * w j : ℕ) : ℝ≥0∞) / (Q : ℝ≥0∞) := by
    intro i j
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have hmul_inv : (D2 : ℝ≥0∞)⁻¹ * (D2 : ℝ≥0∞)⁻¹ = (Q : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by exact_mod_cast (show D2 ≠ 0 by omega)))
        (Or.inl (ENNReal.natCast_ne_top _)), hdenom]
    calc (w i : ℝ≥0∞) * (D2 : ℝ≥0∞)⁻¹ * ((w j : ℝ≥0∞) * (D2 : ℝ≥0∞)⁻¹)
        = (w i : ℝ≥0∞) * (w j : ℝ≥0∞) * ((D2 : ℝ≥0∞)⁻¹ * (D2 : ℝ≥0∞)⁻¹) := by ring
      _ = ((w i * w j : ℕ) : ℝ≥0∞) * (Q : ℝ≥0∞)⁻¹ := by rw [hmul_inv, ← Nat.cast_mul (w i) (w j)]
  have hstep_ij : ∀ i : Fin K,
      ∑ b₁ : Bool, ((w i : ℝ≥0∞) / (D2 : ℝ≥0∞)) *
        (∑ j : Fin K, ∑ b₂ : Bool, ((w j : ℝ≥0∞) / (D2 : ℝ≥0∞)) *
          (((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).1 : ℝ≥0∞) +
           ((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).2 : ℝ≥0∞) * Ek)) =
      ∑ j : Fin K,
        (((w i * w j * blockM4 n (gens i) (gens j) : ℕ) : ℝ≥0∞) / (Q : ℝ≥0∞) +
         (((w i * w j * blockP4 n (gens i) (gens j) : ℕ) : ℝ≥0∞) / (Q : ℝ≥0∞)) * Ek) := by
    intro i
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfactor : ∀ b₁ : Bool,
        ∑ b₂ : Bool, ((w i : ℝ≥0∞) / (D2 : ℝ≥0∞)) *
          (((w j : ℝ≥0∞) / (D2 : ℝ≥0∞)) *
            (((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).1 : ℝ≥0∞) +
             ((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).2 : ℝ≥0∞) * Ek)) =
        (((w i * w j : ℕ) : ℝ≥0∞) / (Q : ℝ≥0∞)) *
          (∑ b₂ : Bool,
            ((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).1 : ℝ≥0∞) +
            (∑ b₂ : Bool,
              ((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).2 : ℝ≥0∞)) * Ek) := by
      intro b₁
      simp_rw [← mul_assoc, hcoeff i j, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp_rw [hfactor]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_bool_blockOutcome_fst n (gens i) (gens j) hσ₁ hσ₂,
      sum_bool_blockOutcome_snd n (gens i) (gens j) hσ₁ hσ₂,
      mul_add, ← mul_assoc]
    simp only [div_eq_mul_inv, Nat.cast_mul]
    ring
  refine le_of_eq ?_
  change ∑ i : Fin K, ∑ b₁ : Bool, ((w i : ℝ≥0∞) / (D2 : ℝ≥0∞)) *
    (∑ j : Fin K, ∑ b₂ : Bool, ((w j : ℝ≥0∞) / (D2 : ℝ≥0∞)) *
      (((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).1 : ℝ≥0∞) +
       ((blockOutcome n (σ₁ * stepVal b₁) (σ₂ * stepVal b₂) (gens i) (gens j)).2 : ℝ≥0∞) * Ek)) = _
  simp_rw [hstep_ij, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsumM : ∑ i : Fin K, ∑ j : Fin K,
      (((w i * w j * blockM4 n (gens i) (gens j) : ℕ) : ℝ≥0∞) / (Q : ℝ≥0∞)) =
      (numM : ℝ≥0∞) / (Q : ℝ≥0∞) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, numM, Nat.cast_sum]
  have hsumP : ∑ i : Fin K, ∑ j : Fin K,
      (((w i * w j * blockP4 n (gens i) (gens j) : ℕ) : ℝ≥0∞) / (Q : ℝ≥0∞)) =
      (numP : ℝ≥0∞) / (Q : ℝ≥0∞) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, numP, Nat.cast_sum]
  rw [hsumM, hsumP]

/-- General renewal upper bound for an `n`-Markovian distance-preserving family of generators:
for every initial orientation `(σ₁, σ₂) ∈ {±1}²`, the expected meeting time is at most
`numM / (4 D² - numP)`. -/
lemma lintegral_orientedMeetingTime_markov_le {K n : ℕ} (hn : 0 < n)
    (gens : Fin K → Fin n → Bool) (w : Fin K → ℕ)
    (hD : 0 < ∑ i : Fin K, w i)
    (hdp : ∀ i j : Fin K, IsDistancePreserving n (gens i) (gens j))
    (hP : ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockP4 n (gens i) (gens j) <
          4 * (∑ i : Fin K, w i) ^ 2)
    {σ₁ σ₂ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    let π := markovSeqMeasure w hD
    let path : (ℕ → Fin K × Bool) → PureStrategy :=
      fun ω => pathToPure (blockSeqToGrid n hn gens ω)
    let D := ∑ i : Fin K, w i
    let numM := ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockM4 n (gens i) (gens j)
    let numP := ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockP4 n (gens i) (gens j)
    ∫⁻ p, orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (path p.1) (path p.2) ∂(π.prod π) ≤
      (numM : ℝ≥0∞) / ((4 * D ^ 2 - numP : ℕ) : ℝ≥0∞) := by
  intro π path D numM numP
  have hpath : Measurable path := measurable_pathToPure.comp (measurable_blockSeqToGrid n hn gens)
  have hpath2 : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
      (path p.1, path p.2)) :=
    (hpath.comp measurable_fst).prodMk (hpath.comp measurable_snd)
  let Q : ℕ := 4 * D ^ 2
  let E : ℕ → ℝ≥0∞ := fun k =>
    ∫⁻ p, truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) k (path p.1) (path p.2) ∂(π.prod π)
  have hrec : ∀ k : ℕ,
      E (k + 1) ≤ (numM : ℝ≥0∞) / (Q : ℝ≥0∞) + ((numP : ℝ≥0∞) / (Q : ℝ≥0∞)) * E k :=
    fun k => lintegral_truncMeet_markov_rec hn gens w hD hdp hσ₁ hσ₂ k
  let R : ℕ := Q - numP
  have hR_pos : 0 < R := Nat.sub_pos_of_lt hP
  have hQ_eq : Q = R + numP := (Nat.sub_add_cancel (le_of_lt hP)).symm
  have hB_fix :
      (numM : ℝ≥0∞) / (Q : ℝ≥0∞) + ((numP : ℝ≥0∞) / (Q : ℝ≥0∞)) * ((numM : ℝ≥0∞) / (R : ℝ≥0∞)) =
        (numM : ℝ≥0∞) / (R : ℝ≥0∞) := by
    have hQ_ne0 : (Q : NNReal) ≠ 0 := by
      exact_mod_cast (show Q ≠ 0 by dsimp [Q]; positivity)
    have hR_ne0 : (R : NNReal) ≠ 0 := by exact_mod_cast hR_pos.ne'
    have hnn : (numM : NNReal) / (Q : NNReal) +
        ((numP : NNReal) / (Q : NNReal)) * ((numM : NNReal) / (R : NNReal)) =
        (numM : NNReal) / (R : NNReal) := by
      have hQ_nn : (Q : NNReal) = (R : NNReal) + (numP : NNReal) := by exact_mod_cast hQ_eq
      field_simp [hQ_ne0, hR_ne0]
      rw [hQ_nn]
    have hcoe := congrArg (fun x : NNReal => (x : ℝ≥0∞)) hnn
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div hQ_ne0, ENNReal.coe_div hR_ne0,
      ENNReal.coe_natCast] using hcoe
  have hEk_le : ∀ k : ℕ, E k ≤ (numM : ℝ≥0∞) / (R : ℝ≥0∞) := by
    intro k
    induction k with
    | zero =>
      have hE0 : E 0 = 0 := by simp [E, truncMeet]
      rw [hE0]
      exact bot_le
    | succ k ih =>
      calc E (k + 1)
          ≤ (numM : ℝ≥0∞) / (Q : ℝ≥0∞) + ((numP : ℝ≥0∞) / (Q : ℝ≥0∞)) * E k := hrec k
        _ ≤ (numM : ℝ≥0∞) / (Q : ℝ≥0∞) +
              ((numP : ℝ≥0∞) / (Q : ℝ≥0∞)) * ((numM : ℝ≥0∞) / (R : ℝ≥0∞)) :=
            add_le_add le_rfl (by gcongr)
        _ = (numM : ℝ≥0∞) / (R : ℝ≥0∞) := hB_fix
  have hiSup_eq :
      ∫⁻ p, orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (path p.1) (path p.2) ∂(π.prod π) =
        ⨆ k : ℕ, E k := by
    have hcongr : ∫⁻ p, orientedMeetingTime (σ₁ : ℝ) (σ₂ : ℝ) (path p.1) (path p.2) ∂(π.prod π) =
        ∫⁻ p, (⨆ k : ℕ, truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) k (path p.1) (path p.2)) ∂(π.prod π) :=
      lintegral_congr fun p => (iSup_truncMeet hn (σ₁ : ℝ) (σ₂ : ℝ) (path p.1) (path p.2)).symm
    rw [hcongr]
    exact lintegral_iSup
      (fun k => (measurable_truncMeet n (by rcases hσ₁ with rfl | rfl <;> norm_num) (by rcases hσ₂ with rfl | rfl <;> norm_num) k).comp hpath2)
      (fun k₁ k₂ hle p => monotone_truncMeet n (σ₁ : ℝ) (σ₂ : ℝ) hle (path p.1, path p.2))
  rw [hiSup_eq]
  exact iSup_le hEk_le

/-- Main `n`-Markovian distance-preserving upper bound on Alpern's symmetric rendezvous value `R^s`. -/
/-- Expected symmetric meeting time bound for the explicit `n`-Markovian strategy `markovMixed`. -/
theorem symmExpectedTime_markovMixed_le {K n : ℕ} (hn : 0 < n)
    (gens : Fin K → Fin n → Bool) (w : Fin K → ℕ)
    (hD : 0 < ∑ i : Fin K, w i)
    (hdp : ∀ i j : Fin K, IsDistancePreserving n (gens i) (gens j))
    (hP : ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockP4 n (gens i) (gens j) <
          4 * (∑ i : Fin K, w i) ^ 2) :
    symmExpectedTime (markovMixed n hn gens w hD) ≤
      ENNReal.ofReal
        (((∑ i : Fin K, ∑ j : Fin K, w i * w j * blockM4 n (gens i) (gens j) : ℕ) : ℝ) /
         ((4 * (∑ i : Fin K, w i) ^ 2 -
           ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockP4 n (gens i) (gens j) : ℕ) : ℝ)) := by
  set D := ∑ i : Fin K, w i
  set numM := ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockM4 n (gens i) (gens j)
  set numP := ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockP4 n (gens i) (gens j)
  set R := 4 * D ^ 2 - numP
  set B : ℝ≥0∞ := (numM : ℝ≥0∞) / (R : ℝ≥0∞)
  set x := markovMixed n hn gens w hD
  set π := markovSeqMeasure w hD
  let path : (ℕ → Fin K × Bool) → PureStrategy :=
    fun ω => pathToPure (blockSeqToGrid n hn gens ω)
  have hπ : IsProbabilityMeasure π := isProbabilityMeasure_markovSeqMeasure w hD
  have hpath : Measurable path := measurable_pathToPure.comp (measurable_blockSeqToGrid n hn gens)
  have hpath2 : Measurable (Prod.map path path) := hpath.prodMap hpath
  have hprod : x.measure.prod x.measure = (π.prod π).map (Prod.map path path) :=
    Measure.map_prod_map π π hpath hpath
  have hsymm : symmExpectedTime x ≤ B := by
    unfold symmExpectedTime
    rw [hprod, lintegral_map measurable_symmMeetingTime hpath2]
    unfold symmMeetingTime
    have hm11 : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
        orientedMeetingTime 1 1 (path p.1) (path p.2)) :=
      (measurable_orientedMeetingTime (δ₁ := 1) (δ₂ := 1) (by norm_num) (by norm_num)).comp hpath2
    have hm22 : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
        orientedMeetingTime (-1) (-1) (path p.1) (path p.2)) :=
      (measurable_orientedMeetingTime (δ₁ := (-1)) (δ₂ := (-1)) (by norm_num) (by norm_num)).comp hpath2
    have hm12 : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
        orientedMeetingTime 1 (-1) (path p.1) (path p.2)) :=
      (measurable_orientedMeetingTime (δ₁ := 1) (δ₂ := (-1)) (by norm_num) (by norm_num)).comp hpath2
    have hm21 : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
        orientedMeetingTime (-1) 1 (path p.1) (path p.2)) :=
      (measurable_orientedMeetingTime (δ₁ := (-1)) (δ₂ := 1) (by norm_num) (by norm_num)).comp hpath2
    have hm12' : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
        orientedMeetingTime 1 1 (path p.1) (path p.2) +
        orientedMeetingTime (-1) (-1) (path p.1) (path p.2)) := by fun_prop
    have hm123' : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
        orientedMeetingTime 1 1 (path p.1) (path p.2) +
        orientedMeetingTime (-1) (-1) (path p.1) (path p.2) +
        orientedMeetingTime 1 (-1) (path p.1) (path p.2)) := by fun_prop
    have hm1234' : Measurable (fun p : (ℕ → Fin K × Bool) × (ℕ → Fin K × Bool) =>
        orientedMeetingTime 1 1 (path p.1) (path p.2) +
        orientedMeetingTime (-1) (-1) (path p.1) (path p.2) +
        orientedMeetingTime 1 (-1) (path p.1) (path p.2) +
        orientedMeetingTime (-1) 1 (path p.1) (path p.2)) := by fun_prop
    dsimp only [Prod.map]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ hm1234',
      lintegral_add_left hm123',
      lintegral_add_left hm12',
      lintegral_add_left hm11]
    have h11 := lintegral_orientedMeetingTime_markov_le hn gens w hD hdp hP (Or.inl rfl) (Or.inl rfl)
    have h22 := lintegral_orientedMeetingTime_markov_le hn gens w hD hdp hP (Or.inr rfl) (Or.inr rfl)
    have h12 := lintegral_orientedMeetingTime_markov_le hn gens w hD hdp hP (Or.inl rfl) (Or.inr rfl)
    have h21 := lintegral_orientedMeetingTime_markov_le hn gens w hD hdp hP (Or.inr rfl) (Or.inl rfl)
    simp only [Int.cast_one, Int.cast_neg] at h11 h22 h12 h21
    calc (∫⁻ p, orientedMeetingTime 1 1 (path p.1) (path p.2) ∂(π.prod π) +
          ∫⁻ p, orientedMeetingTime (-1) (-1) (path p.1) (path p.2) ∂(π.prod π) +
          ∫⁻ p, orientedMeetingTime 1 (-1) (path p.1) (path p.2) ∂(π.prod π) +
          ∫⁻ p, orientedMeetingTime (-1) 1 (path p.1) (path p.2) ∂(π.prod π)) * 4⁻¹
        ≤ (B + B + B + B) * 4⁻¹ :=
          by gcongr
      _ = B := by
          have h4B : B + B + B + B = 4 * B := by
            rw [show (4 : ℝ≥0∞) = 1 + 1 + 1 + 1 by norm_num]
            ring
          rw [h4B, mul_comm 4 B, mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  have hB_eq : B = ENNReal.ofReal ((numM : ℝ) / (R : ℝ)) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hP
    rw [ENNReal.ofReal_div_of_pos hR_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact hB_eq ▸ hsymm

/-- Main `n`-Markovian distance-preserving upper bound on Alpern's symmetric rendezvous value `R^s`. -/
theorem symmetricRendezvousValue_le_markov {K n : ℕ} (hn : 0 < n)
    (gens : Fin K → Fin n → Bool) (w : Fin K → ℕ)
    (hD : 0 < ∑ i : Fin K, w i)
    (hdp : ∀ i j : Fin K, IsDistancePreserving n (gens i) (gens j))
    (hP : ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockP4 n (gens i) (gens j) <
          4 * (∑ i : Fin K, w i) ^ 2) :
    symmetricRendezvousValue ≤
      ENNReal.ofReal
        (((∑ i : Fin K, ∑ j : Fin K, w i * w j * blockM4 n (gens i) (gens j) : ℕ) : ℝ) /
         ((4 * (∑ i : Fin K, w i) ^ 2 -
           ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockP4 n (gens i) (gens j) : ℕ) : ℝ)) :=
  le_trans (iInf_le _ (markovMixed n hn gens w hD))
    (symmExpectedTime_markovMixed_le hn gens w hD hdp hP)

end MathCS.SymmetricRendezvous
