module

public import MathCS.SymmetricRendezvous.ProblemStatement
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Grid Domination Theorem on the Directed Line (Han–Du–Vera–Zuluaga 2008, Theorem 1)

Adapted from `PALOMAR-2026-12-05-000052`
(`truth-mines/alpern-symmetric-rendezvous@2910f0374225`, `AlpernRendezvous/GridDomination.lean`,
MIT License, Copyright (c) 2026 Toru Tanaka).

Proves that every continuous unit-speed strategy `s : PureStrategy` can be Borel-measurably
projected to an integer-turn grid walk `gridProject s : Path` such that for all
`s₁ s₂ : PureStrategy`:

* `orientedMeetingTime 1 1 (pathToPure (gridProject s₁)) (pathToPure (gridProject s₂))
    ≤ orientedMeetingTime 1 1 s₁ s₂`,
* `dirMeetingTime (pathToPure (gridProject s₁)) (pathToPure (gridProject s₂))
    ≤ dirMeetingTime s₁ s₂`, and hence
* `directedRendezvousValue` equals the infimum of `dirExpectedTime` over probability measures
  on `Path := ℕ → Bool`.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

namespace MathCS.SymmetricRendezvous

section PathHelpers

lemma disp_congr {p₁ p₂ : Path} {k : ℕ} (h : ∀ j < k, p₁ j = p₂ j) :
    disp p₁ k = disp p₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [disp]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

@[simp] lemma pathToPure_nat (p : Path) (k : ℕ) :
    (pathToPure p).pos (k : NNReal) = (disp p k : ℝ) :=
  pathPosNN_natCast p k

lemma continuous_pathToPure : Continuous pathToPure := by
  refine continuous_induced_rng.mpr (continuous_pi fun t => ?_)
  set k := Nat.floor (t : ℝ)
  rw [continuous_iff_continuousAt]
  intro p₀
  have hmem : {p : Path | ∀ j < k + 1, p j = p₀ j} ∈ nhds p₀ := by
    have hopen : IsOpen (⋂ j : Fin (k + 1), {p : Path | p j.1 = p₀ j.1}) := by
      refine isOpen_iInter_of_finite fun j => ?_
      have h1 : IsOpen ((fun p : Path => p j.1) ⁻¹' ({p₀ j.1} : Set Bool)) :=
        (isOpen_discrete ({p₀ j.1} : Set Bool)).preimage (continuous_apply j.1)
      simpa [Set.preimage, Set.mem_singleton_iff] using h1
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
    · simp
    · intro p hp j hj
      exact Set.mem_iInter.mp hp ⟨j, hj⟩
  refine (continuousAt_const (y := pathPosNN p₀ t)).congr ?_
  filter_upwards [hmem] with p hg
  change pathPosNN p₀ t = pathPosNN p t
  unfold pathPosNN
  rw [disp_congr (fun j hj => (hg j (Nat.lt_succ_of_lt hj)).symm),
    (hg k (Nat.lt_succ_self k)).symm]

lemma measurable_pathToPure : Measurable pathToPure :=
  continuous_pathToPure.measurable

lemma abs_pos_le (s : PureStrategy) (t : NNReal) : |s.pos t| ≤ (t : ℝ) := by
  have h := s.abs_sub_le t 0
  rw [s.pos_zero, sub_zero, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] at h
  exact h

lemma continuous_pos (s : PureStrategy) : Continuous s.pos :=
  s.lipschitz.continuous

lemma orientedMeetingTime_le_of_eq {δ₁ δ₂ : ℝ} {s₁ s₂ : PureStrategy} {r : NNReal}
    (h : δ₁ * s₁.pos r = 2 + δ₂ * s₂.pos r) :
    orientedMeetingTime δ₁ δ₂ s₁ s₂ ≤ (r : ℝ≥0∞) :=
  sInf_le ⟨r, rfl, h⟩

end PathHelpers

section DiagonalCoords

/-- Forward diagonal coordinate `u(t) = (t + s(t)) / 2`. -/
noncomputable def diagU (s : PureStrategy) (t : NNReal) : ℝ :=
  ((t : ℝ) + s.pos t) / 2

/-- Backward diagonal coordinate `v(t) = (t - s(t)) / 2`. -/
noncomputable def diagV (s : PureStrategy) (t : NNReal) : ℝ :=
  ((t : ℝ) - s.pos t) / 2

@[simp] lemma diagU_zero (s : PureStrategy) : diagU s 0 = 0 := by
  simp [diagU, s.pos_zero]

@[simp] lemma diagV_zero (s : PureStrategy) : diagV s 0 = 0 := by
  simp [diagV, s.pos_zero]

lemma diagU_add_diagV (s : PureStrategy) (t : NNReal) :
    diagU s t + diagV s t = (t : ℝ) := by
  unfold diagU diagV; ring

lemma diagU_nonneg (s : PureStrategy) (t : NNReal) : 0 ≤ diagU s t := by
  unfold diagU
  have h := (abs_le.mp (abs_pos_le s t)).1
  linarith

lemma diagV_nonneg (s : PureStrategy) (t : NNReal) : 0 ≤ diagV s t := by
  unfold diagV
  have h := (abs_le.mp (abs_pos_le s t)).2
  linarith

lemma monotone_diagU (s : PureStrategy) : Monotone (diagU s) := by
  intro t₁ t₂ hle
  unfold diagU
  have hdist := s.abs_sub_le t₂ t₁
  have ht : (t₁ : ℝ) ≤ (t₂ : ℝ) := hle
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hdist
  have h1 := (abs_le.mp hdist).1
  linarith

lemma monotone_diagV (s : PureStrategy) : Monotone (diagV s) := by
  intro t₁ t₂ hle
  unfold diagV
  have hdist := s.abs_sub_le t₂ t₁
  have ht : (t₁ : ℝ) ≤ (t₂ : ℝ) := hle
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hdist
  have h2 := (abs_le.mp hdist).2
  linarith

lemma diagV_sub_le (s : PureStrategy) {t₁ t₂ : NNReal} (hle : t₁ ≤ t₂) :
    diagV s t₂ - diagV s t₁ ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
  unfold diagV
  have hdist := s.abs_sub_le t₂ t₁
  have ht : (t₁ : ℝ) ≤ (t₂ : ℝ) := hle
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hdist
  have h1 := (abs_le.mp hdist).1
  linarith

lemma continuous_diagU (s : PureStrategy) : Continuous (diagU s) :=
  (NNReal.continuous_coe.add (continuous_pos s)).div_const 2

lemma measurable_diagU_eval (t : NNReal) : Measurable (fun s : PureStrategy => diagU s t) :=
  (measurable_const.add (PureStrategy.measurable_eval t)).div_const 2

lemma measurable_diagV_eval (t : NNReal) : Measurable (fun s : PureStrategy => diagV s t) :=
  (measurable_const.sub (PureStrategy.measurable_eval t)).div_const 2

end DiagonalCoords

section GridProjection

/-- Set of achievable forward-diagonal floor values at total grid step budget `k`. -/
def diagASet (s : PureStrategy) (k : ℕ) : Set ℕ :=
  { a : ℕ | ∃ t : NNReal, a = ⌊diagU s t⌋₊ ∧ ⌊diagU s t⌋₊ + ⌊diagV s t⌋₊ ≤ k }

lemma diagASet_nonempty (s : PureStrategy) (k : ℕ) : (diagASet s k).Nonempty :=
  ⟨0, 0, by simp, by simp⟩

lemma diagASet_bddAbove (s : PureStrategy) (k : ℕ) : BddAbove (diagASet s k) :=
  ⟨k, by rintro a ⟨t, rfl, hle⟩; omega⟩

/-- Cumulative number of `+1` steps taken by `gridProject s` among its first `k` steps. -/
noncomputable def diagA (s : PureStrategy) (k : ℕ) : ℕ :=
  sSup (diagASet s k)

lemma diagA_mem (s : PureStrategy) (k : ℕ) : diagA s k ∈ diagASet s k :=
  Nat.sSup_mem (diagASet_nonempty s k) (diagASet_bddAbove s k)

lemma diagA_le (s : PureStrategy) (k : ℕ) : diagA s k ≤ k := by
  obtain ⟨t, h1, h2⟩ := diagA_mem s k
  omega

@[simp] lemma diagA_zero (s : PureStrategy) : diagA s 0 = 0 :=
  Nat.eq_zero_of_le_zero (diagA_le s 0)

lemma diagA_mono_step (s : PureStrategy) (k : ℕ) : diagA s k ≤ diagA s (k + 1) := by
  refine csSup_le_csSup (diagASet_bddAbove s (k + 1)) (diagASet_nonempty s k) ?_
  rintro a ⟨t, ha, hle⟩
  exact ⟨t, ha, Nat.le_succ_of_le hle⟩

lemma diagA_succ_le (s : PureStrategy) (k : ℕ) : diagA s (k + 1) ≤ diagA s k + 1 := by
  set a := diagA s (k + 1)
  obtain ⟨t, ha, hle⟩ := diagA_mem s (k + 1)
  change a = ⌊diagU s t⌋₊ at ha
  by_cases ha0 : a = 0
  · omega
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    let y : ℝ := (a : ℝ) - 1 / 2
    have hy_lo : diagU s 0 ≤ y := by
      rw [diagU_zero]
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      dsimp [y]; linarith
    have hy_hi : y ≤ diagU s t := by
      have hfl : (a : ℝ) ≤ diagU s t := by
        rw [ha]; exact Nat.floor_le (diagU_nonneg s t)
      dsimp [y]; linarith
    have hmem_Icc : y ∈ Set.Icc (diagU s 0) (diagU s t) := ⟨hy_lo, hy_hi⟩
    obtain ⟨t', ht'_Icc, ht'_eq⟩ :=
      intermediate_value_Icc zero_le (continuous_diagU s).continuousOn hmem_Icc
    have hfl_u : ⌊diagU s t'⌋₊ = a - 1 := by
      rw [Nat.floor_eq_iff (diagU_nonneg s t'), ht'_eq]
      have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub ha1, Nat.cast_one]
      rw [hcast]
      dsimp [y]
      constructor <;> linarith
    have hfl_v : ⌊diagV s t'⌋₊ ≤ ⌊diagV s t⌋₊ :=
      Nat.floor_mono (monotone_diagV s ht'_Icc.2)
    have hmem : a - 1 ∈ diagASet s k :=
      ⟨t', hfl_u.symm, by omega⟩
    have hle_sup : a - 1 ≤ diagA s k :=
      le_csSup (diagASet_bddAbove s k) hmem
    omega

lemma diagA_exact (s : PureStrategy) (t₀ : NNReal) :
    diagA s (⌊diagU s t₀⌋₊ + ⌊diagV s t₀⌋₊) = ⌊diagU s t₀⌋₊ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (diagASet_nonempty s _) ?_
    rintro a ⟨t, rfl, hle⟩
    rcases le_total t t₀ with ht | ht
    · exact Nat.floor_mono (monotone_diagU s ht)
    · have hv : ⌊diagV s t₀⌋₊ ≤ ⌊diagV s t⌋₊ := Nat.floor_mono (monotone_diagV s ht)
      omega
  · exact le_csSup (diagASet_bddAbove s _) ⟨t₀, rfl, le_rfl⟩

lemma le_diagA_iff_exists_rat (s : PureStrategy) {k m : ℕ} (hmk : m ≤ k) :
    m ≤ diagA s k ↔
      ∃ q : {q : ℚ // 0 ≤ q},
        (m : ℝ) ≤ diagU s ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ ∧
        diagV s ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ < ((k + 1 - m : ℕ) : ℝ) := by
  constructor
  · intro hm
    obtain ⟨t, hfl_eq, hsum_le⟩ := diagA_mem s k
    have hm_u : (m : ℝ) ≤ diagU s t := by
      have hm_fl : (m : ℝ) ≤ (⌊diagU s t⌋₊ : ℝ) := by exact_mod_cast (hfl_eq ▸ hm)
      exact le_trans hm_fl (Nat.floor_le (diagU_nonneg s t))
    have hv_lt : diagV s t < ((k + 1 - m : ℕ) : ℝ) := by
      have hv_fl : ⌊diagV s t⌋₊ + 1 ≤ k + 1 - m := by omega
      have hv_fl' : (⌊diagV s t⌋₊ : ℝ) + 1 ≤ ((k + 1 - m : ℕ) : ℝ) := by exact_mod_cast hv_fl
      exact lt_of_lt_of_le (Nat.lt_floor_add_one (diagV s t)) hv_fl'
    let δ : ℝ := ((k + 1 - m : ℕ) : ℝ) - diagV s t
    have hδ : 0 < δ := sub_pos.mpr hv_lt
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + δ by linarith)
    have hq_nn : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg (le_of_lt hq_lo)
      exact_mod_cast this
    let tq : NNReal := ⟨(q : ℝ), by exact_mod_cast hq_nn⟩
    have ht_le : t ≤ tq := le_of_lt hq_lo
    refine ⟨⟨q, hq_nn⟩, le_trans hm_u (monotone_diagU s ht_le), ?_⟩
    have hv_step : diagV s tq - diagV s t ≤ (tq : ℝ) - (t : ℝ) := diagV_sub_le s ht_le
    have htq_lt : (tq : ℝ) - (t : ℝ) < δ := by
      change (q : ℝ) - (t : ℝ) < δ
      linarith
    dsimp [δ] at htq_lt
    linarith
  · rintro ⟨q, hu, hv⟩
    let tq : NNReal := ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩
    have hmem_Icc : (m : ℝ) ∈ Set.Icc (diagU s 0) (diagU s tq) := by
      rw [diagU_zero]
      exact ⟨Nat.cast_nonneg m, hu⟩
    obtain ⟨t, ht_Icc, ht_eq⟩ :=
      intermediate_value_Icc zero_le (continuous_diagU s).continuousOn hmem_Icc
    have hfl_u : ⌊diagU s t⌋₊ = m := by
      rw [ht_eq, Nat.floor_natCast]
    have hv_t : diagV s t < ((k + 1 - m : ℕ) : ℝ) :=
      lt_of_le_of_lt (monotone_diagV s ht_Icc.2) hv
    have hfl_v : ⌊diagV s t⌋₊ < k + 1 - m :=
      (Nat.floor_lt (diagV_nonneg s t)).mpr hv_t
    have hmem : m ∈ diagASet s k := ⟨t, hfl_u.symm, by omega⟩
    exact le_csSup (diagASet_bddAbove s k) hmem

lemma measurableSet_le_diagA (k m : ℕ) :
    MeasurableSet {s : PureStrategy | m ≤ diagA s k} := by
  by_cases hmk : m ≤ k
  · have heq : {s : PureStrategy | m ≤ diagA s k} =
        ⋃ q : {q : ℚ // 0 ≤ q},
          ({s : PureStrategy | (m : ℝ) ≤ diagU s ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩} ∩
           {s : PureStrategy |
             diagV s ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ < ((k + 1 - m : ℕ) : ℝ)}) := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact le_diagA_iff_exists_rat s hmk
    rw [heq]
    refine MeasurableSet.iUnion fun q => ?_
    let tq : NNReal := ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩
    exact (measurableSet_le measurable_const (measurable_diagU_eval tq)).inter
      (measurableSet_lt (measurable_diagV_eval tq) measurable_const)
  · have hempty : {s : PureStrategy | m ≤ diagA s k} = ∅ := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      have := diagA_le s k
      omega
    rw [hempty]
    exact MeasurableSet.empty

lemma measurableSet_diagA_eq (k m : ℕ) :
    MeasurableSet {s : PureStrategy | diagA s k = m} := by
  have heq : {s : PureStrategy | diagA s k = m} =
      {s : PureStrategy | m ≤ diagA s k} \ {s : PureStrategy | m + 1 ≤ diagA s k} := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_sdiff]
    omega
  rw [heq]
  exact (measurableSet_le_diagA k m).diff (measurableSet_le_diagA k (m + 1))

/-- Borel-measurable projection of any continuous pure strategy onto a discrete grid walk
`Path := ℕ → Bool` (Han–Du–Vera–Zuluaga 2008, Theorem 1). -/
noncomputable def gridProject (s : PureStrategy) : Path :=
  fun k => decide (diagA s (k + 1) = diagA s k + 1)

lemma measurable_gridProject : Measurable gridProject := by
  rw [measurable_pi_iff]
  intro k S _
  have htrue : MeasurableSet {s : PureStrategy | gridProject s k = true} := by
    have heq : {s : PureStrategy | gridProject s k = true} =
        ⋃ m : ℕ, ({s : PureStrategy | diagA s k = m} ∩
                  {s : PureStrategy | diagA s (k + 1) = m + 1}) := by
      ext s
      simp only [gridProject, decide_eq_true_eq, Set.mem_setOf_eq, Set.mem_iUnion,
        Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨diagA s k, rfl, h⟩
      · rintro ⟨m, rfl, h⟩; exact h
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      (measurableSet_diagA_eq k m).inter (measurableSet_diagA_eq (k + 1) (m + 1))
  have hfalse : MeasurableSet {s : PureStrategy | gridProject s k = false} := by
    have heq : {s : PureStrategy | gridProject s k = false} =
        {s : PureStrategy | gridProject s k = true}ᶜ := by
      ext s
      cases h : gridProject s k <;> simp [h]
    rw [heq]
    exact htrue.compl
  have hpre : (fun s : PureStrategy => gridProject s k) ⁻¹' S =
      ⋃ b ∈ S, {s : PureStrategy | gridProject s k = b} := by
    ext s
    simp
  rw [hpre]
  refine MeasurableSet.biUnion S.to_countable fun b _ => ?_
  cases b
  · exact hfalse
  · exact htrue

lemma disp_gridProject (s : PureStrategy) (k : ℕ) :
    disp (gridProject s) k = 2 * (diagA s k : ℤ) - (k : ℤ) := by
  induction k with
  | zero => simp [disp]
  | succ k ih =>
    simp only [disp, ih]
    have hlo := diagA_mono_step s k
    have hhi := diagA_succ_le s k
    dsimp [gridProject]
    by_cases hstep : diagA s (k + 1) = diagA s k + 1
    · simp only [hstep, decide_true, stepVal, ite_true]
      push_cast; ring
    · have heq : diagA s (k + 1) = diagA s k := by omega
      rw [decide_eq_false hstep, heq]
      simp only [stepVal, Bool.false_eq_true, ↓reduceIte]
      push_cast; ring

/-- Pointwise domination of oriented meeting times under `gridProject`
(Han–Du–Vera–Zuluaga 2008, Theorem 1). -/
theorem orientedMeetingTime_gridProject_le (s₁ s₂ : PureStrategy) :
    orientedMeetingTime 1 1 (pathToPure (gridProject s₁)) (pathToPure (gridProject s₂)) ≤
      orientedMeetingTime 1 1 s₁ s₂ := by
  refine le_sInf ?_
  rintro t ⟨r, rfl, hmeet⟩
  have hu : diagU s₁ r = diagU s₂ r + 1 := by
    unfold diagU; linarith
  have hv : diagV s₂ r = diagV s₁ r + 1 := by
    unfold diagV; linarith
  have hfl_u : ⌊diagU s₁ r⌋₊ = ⌊diagU s₂ r⌋₊ + 1 := by
    rw [hu, Nat.floor_add_one (diagU_nonneg s₂ r)]
  have hfl_v : ⌊diagV s₂ r⌋₊ = ⌊diagV s₁ r⌋₊ + 1 := by
    rw [hv, Nat.floor_add_one (diagV_nonneg s₁ r)]
  set k₀ : ℕ := ⌊diagU s₁ r⌋₊ + ⌊diagV s₁ r⌋₊
  have hk₀_eq : k₀ = ⌊diagU s₂ r⌋₊ + ⌊diagV s₂ r⌋₊ := by omega
  have hA₁ : diagA s₁ k₀ = ⌊diagU s₁ r⌋₊ := diagA_exact s₁ r
  have hA₂ : diagA s₂ k₀ = ⌊diagU s₂ r⌋₊ := by
    rw [hk₀_eq]; exact diagA_exact s₂ r
  have hgrid_meet :
      disp (gridProject s₁) k₀ = 2 + disp (gridProject s₂) k₀ := by
    rw [disp_gridProject, disp_gridProject, hA₁, hA₂, hfl_u]
    push_cast; ring
  have hpure_meet :
      1 * (pathToPure (gridProject s₁)).pos (k₀ : NNReal) =
        2 + 1 * (pathToPure (gridProject s₂)).pos (k₀ : NNReal) := by
    rw [pathToPure_nat, pathToPure_nat]
    exact_mod_cast (show (1 : ℤ) * disp (gridProject s₁) k₀ =
      2 + 1 * disp (gridProject s₂) k₀ by omega)
  have hk₀_le_r : (k₀ : NNReal) ≤ r := by
    change (k₀ : ℝ) ≤ (r : ℝ)
    have h1 : (⌊diagU s₁ r⌋₊ : ℝ) ≤ diagU s₁ r := Nat.floor_le (diagU_nonneg s₁ r)
    have h2 : (⌊diagV s₁ r⌋₊ : ℝ) ≤ diagV s₁ r := Nat.floor_le (diagV_nonneg s₁ r)
    have hsum : diagU s₁ r + diagV s₁ r = (r : ℝ) := diagU_add_diagV s₁ r
    have hk₀_cast : (k₀ : ℝ) = (⌊diagU s₁ r⌋₊ : ℝ) + (⌊diagV s₁ r⌋₊ : ℝ) := by
      dsimp [k₀]; push_cast; rfl
    linarith
  exact le_trans (orientedMeetingTime_le_of_eq hpure_meet) (ENNReal.coe_le_coe.mpr hk₀_le_r)

/-- Pointwise domination of directed-line meeting times under `gridProject`. -/
theorem dirMeetingTime_gridProject_le (s₁ s₂ : PureStrategy) :
    dirMeetingTime (pathToPure (gridProject s₁)) (pathToPure (gridProject s₂)) ≤
      dirMeetingTime s₁ s₂ := by
  unfold dirMeetingTime
  exact ENNReal.div_le_div_right
    (add_le_add (orientedMeetingTime_gridProject_le s₁ s₂)
      (orientedMeetingTime_gridProject_le s₂ s₁)) 2

/-- Directed-line rendezvous value equals the infimum of expected meeting time over
probability measures on `Path := ℕ → Bool` (Han–Du–Vera–Zuluaga 2008, Theorem 1). -/
theorem directedRendezvousValue_eq_gridInf :
    directedRendezvousValue =
      ⨅ (μ : Measure Path) (_ : IsProbabilityMeasure μ),
        dirExpectedTime ⟨μ.map pathToPure,
          Measure.isProbabilityMeasure_map measurable_pathToPure.aemeasurable⟩ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun μ => le_iInf fun hμ => ?_
    exact iInf_le (fun x : MixedStrategy => dirExpectedTime x)
      ⟨μ.map pathToPure, Measure.isProbabilityMeasure_map measurable_pathToPure.aemeasurable⟩
  · refine le_iInf fun x => ?_
    let μ : Measure Path := x.measure.map gridProject
    have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_gridProject.aemeasurable
    refine le_trans (iInf₂_le μ hμ) ?_
    unfold dirExpectedTime
    let f : PureStrategy → PureStrategy := pathToPure ∘ gridProject
    have hf : Measurable f := measurable_pathToPure.comp measurable_gridProject
    have hmap_eq : μ.map pathToPure = x.measure.map f :=
      Measure.map_map measurable_pathToPure measurable_gridProject
    change ∫⁻ p, dirMeetingTime p.1 p.2 ∂((μ.map pathToPure).prod (μ.map pathToPure)) ≤
      ∫⁻ p, dirMeetingTime p.1 p.2 ∂(x.measure.prod x.measure)
    rw [hmap_eq]
    haveI : IsProbabilityMeasure (x.measure.map f) :=
      Measure.isProbabilityMeasure_map hf.aemeasurable
    rw [lintegral_prod _ measurable_dirMeetingTime.aemeasurable]
    rw [lintegral_prod _ measurable_dirMeetingTime.aemeasurable]
    have hinner : ∀ s₁ : PureStrategy,
        ∫⁻ s₂, dirMeetingTime s₁ s₂ ∂(x.measure.map f) =
          ∫⁻ s₂, dirMeetingTime s₁ (f s₂) ∂x.measure := fun s₁ =>
      lintegral_map
        (measurable_dirMeetingTime.comp (Measurable.prodMk measurable_const measurable_id)) hf
    simp_rw [hinner]
    have houter_meas : Measurable (fun s₁ : PureStrategy =>
        ∫⁻ s₂, dirMeetingTime s₁ (f s₂) ∂x.measure) :=
      (measurable_dirMeetingTime.comp
        (measurable_fst.prodMk (hf.comp measurable_snd))).lintegral_prod_right'
    rw [lintegral_map houter_meas hf]
    refine lintegral_mono fun s₁ => lintegral_mono fun s₂ => ?_
    exact dirMeetingTime_gridProject_le s₁ s₂

end GridProjection

end MathCS.SymmetricRendezvous
