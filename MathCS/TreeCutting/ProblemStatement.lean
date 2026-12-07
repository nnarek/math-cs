module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Optimal Tree-Cutting Time on a 2D Square Grid: Problem Statement

This file formalizes the continuous-time tree-cutting problem on the infinite 2D square grid `ℤ × ℤ`.

## Setting & Rules
* Initially, a finite set `S : Finset (ℤ × ℤ)` of grid cells contains trees (e.g. an `m × n`
  rectangle or `n × n` square), and all cells outside `S` are empty.
* An unlimited supply of workers starts in the infinite empty exterior. At any instant `t ≥ 0`,
  each empty cell can hold at most 1 worker; tree cells cannot be occupied until completely cut.
* Workers move instantaneously through 8-connected empty cells (Moore neighborhood / Chebyshev
  distance 1). Note that any tree can only be cut by already-empty reachable cells, so every
  newly cleared cell is automatically 8-connected to the exterior.
* Each tree requires 1 unit of cumulative work. A worker in empty cell `u` can split its unit
  cutting rate continuously across its 8 Moore neighbors `v ∈ mooreNeighbors u` with non-negative
  rates `r u v t ≥ 0` satisfying `∑ v ∈ mooreNeighbors u, r u v t ≤ 1` for `t ≥ deathTime u`
  (and `0` for `t < deathTime u`, where `deathTime u = 0` for exterior cells `u ∉ S`).
* Tree `v ∈ S` disappears at `deathTime v` when its cumulative received work reaches `1`.

## Main Definitions
* `Cell` — `ℤ × ℤ`.
* `mooreAdj` / `mooreNeighbors` — 8-neighbor (Chebyshev distance 1) adjacency.
* `rectGrid m n` / `squareGrid n` — finite `m × n` and `n × n` blocks of trees.
* `ValidSchedule S` — a valid continuous-time cutting schedule for tree set `S`.
* `makespan sched` — completion time `max_{v ∈ S} deathTime v`.
* `optTime S`, `T_rect m n`, `T_square n` — optimal makespan `T(S)`, `T(m × n)`, `T(n × n)`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace TreeCutting

/-- A cell on the infinite 2D square grid `ℤ²`. -/
abbrev Cell := ℤ × ℤ

/-- Two cells are 8-adjacent (Moore neighbors) iff they are distinct and have Chebyshev distance 1. -/
def mooreAdj (u v : Cell) : Prop :=
  u ≠ v ∧ max |u.1 - v.1| |u.2 - v.2| ≤ 1

instance : DecidableRel mooreAdj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ max |u.1 - v.1| |u.2 - v.2| ≤ 1))

/-- The 8 Moore neighbor offsets in `ℤ²`. -/
def mooreOffsets : Finset Cell :=
  {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)}

/-- The finite set of 8 Moore neighbors of cell `u`. -/
def mooreNeighbors (u : Cell) : Finset Cell :=
  mooreOffsets.image (fun d => (u.1 + d.1, u.2 + d.2))

private lemma card_mooreOffsets : mooreOffsets.card = 8 := by decide

private lemma card_mooreNeighbors (u : Cell) : (mooreNeighbors u).card = 8 := by
  unfold mooreNeighbors
  rw [Finset.card_image_of_injective]
  · exact card_mooreOffsets
  · intro a b h
    simp only [Prod.mk.injEq] at h
    ext <;> omega

private lemma mooreAdj_symm {u v : Cell} (h : mooreAdj u v) : mooreAdj v u := by
  refine ⟨h.1.symm, ?_⟩
  have h1 : |v.1 - u.1| = |u.1 - v.1| := abs_sub_comm v.1 u.1
  have h2 : |v.2 - u.2| = |u.2 - v.2| := abs_sub_comm v.2 u.2
  rw [h1, h2]
  exact h.2

private lemma mem_mooreNeighbors_iff (u v : Cell) : v ∈ mooreNeighbors u ↔ mooreAdj u v := by
  constructor
  · intro hv
    simp only [mooreNeighbors, mooreOffsets, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton] at hv
    rcases hv with ⟨d, hd, rfl⟩
    have hd' : d ≠ (0, 0) ∧ |d.1| ≤ 1 ∧ |d.2| ≤ 1 := by
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨hne, h1, h2⟩ := hd'
    refine ⟨fun h => hne ?_, ?_⟩
    · have h1' : u.1 = u.1 + d.1 := congrArg Prod.fst h
      have h2' : u.2 = u.2 + d.2 := congrArg Prod.snd h
      exact Prod.ext (by show d.1 = 0; omega) (by show d.2 = 0; omega)
    · have e1 : u.1 - (u.1 + d.1) = -d.1 := by ring
      have e2 : u.2 - (u.2 + d.2) = -d.2 := by ring
      show max |u.1 - (u.1 + d.1)| |u.2 - (u.2 + d.2)| ≤ 1
      rw [e1, e2, abs_neg, abs_neg]
      exact max_le h1 h2
  · intro ⟨hne, hdist⟩
    simp only [mooreNeighbors, mooreOffsets, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨(v.1 - u.1, v.2 - u.2), ?_, by ext <;> ring⟩
    have hx : |u.1 - v.1| ≤ 1 := le_trans (le_max_left _ _) hdist
    have hy : |u.2 - v.2| ≤ 1 := le_trans (le_max_right _ _) hdist
    have hx' : -1 ≤ v.1 - u.1 ∧ v.1 - u.1 ≤ 1 := by
      rw [abs_le] at hx; constructor <;> omega
    have hy' : -1 ≤ v.2 - u.2 ∧ v.2 - u.2 ≤ 1 := by
      rw [abs_le] at hy; constructor <;> omega
    have hne' : v.1 - u.1 ≠ 0 ∨ v.2 - u.2 ≠ 0 := by
      by_contra h
      push_neg at h
      apply hne
      ext <;> omega
    rcases hx' with ⟨hx1, hx2⟩
    rcases hy' with ⟨hy1, hy2⟩
    interval_cases (v.1 - u.1) <;> interval_cases (v.2 - u.2) <;> simp_all

/-- The `m × n` rectangular block of trees `{0, ..., m-1} × {0, ..., n-1}`. -/
def rectGrid (m n : ℕ) : Finset Cell :=
  (Finset.range m).product (Finset.range n) |>.image (fun p => ((p.1 : ℤ), (p.2 : ℤ)))

/-- The `n × n` square block of trees `{0, ..., n-1} × {0, ..., n-1}`. -/
def squareGrid (n : ℕ) : Finset Cell :=
  rectGrid n n

private lemma mem_rectGrid {m n : ℕ} {c : Cell} :
    c ∈ rectGrid m n ↔ (0 ≤ c.1 ∧ c.1 < m) ∧ (0 ≤ c.2 ∧ c.2 < n) := by
  simp only [rectGrid, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    refine ⟨⟨Int.natCast_nonneg a, ?_⟩, ⟨Int.natCast_nonneg b, ?_⟩⟩
    · show (a : ℤ) < m
      exact_mod_cast ha
    · show (b : ℤ) < n
      exact_mod_cast hb
  · rintro ⟨⟨hx0, hxm⟩, ⟨hy0, hyn⟩⟩
    refine ⟨(c.1.toNat, c.2.toNat), ⟨?_, ?_⟩, ?_⟩
    · show c.1.toNat < m
      omega
    · show c.2.toNat < n
      omega
    · ext <;> simp [Int.toNat_of_nonneg, hx0, hy0]

private lemma card_rectGrid (m n : ℕ) : (rectGrid m n).card = m * n := by
  unfold rectGrid
  rw [Finset.card_image_of_injective]
  · simp [Finset.card_product]
  · intro a b h
    simp only [Prod.mk.injEq, Int.natCast_inj] at h
    exact Prod.ext h.1 h.2

private lemma card_squareGrid (n : ℕ) : (squareGrid n).card = n * n :=
  card_rectGrid n n

/-- The exterior boundary of `S`: empty cells outside `S` that are 8-adjacent to at least one tree in `S`. -/
def exteriorBoundary (S : Finset Cell) : Finset Cell :=
  (S.biUnion mooreNeighbors) \ S

/--
A valid continuous-time tree-cutting schedule for a finite set of trees `S`.

* `deathTime c` is the instant when cell `c` becomes empty (`0` for exterior cells `c ∉ S`,
  and `≥ 0` for tree cells `c ∈ S`).
* `rate u v t` is the instantaneous cutting rate applied by a worker in cell `u` onto tree `v`
  at time `t`.
* Workers can only cut Moore neighbors, only after their own cell becomes empty (`t ≥ deathTime u`),
  and with total instantaneous cutting rate at most `1`.
* Every tree `v ∈ S` receives total work `1` over `[0, deathTime v]`.
-/
structure ValidSchedule (S : Finset Cell) where
  deathTime : Cell → ℝ
  rate : Cell → Cell → ℝ → ℝ
  deathTime_nonneg : ∀ c, 0 ≤ deathTime c
  deathTime_ext : ∀ c, c ∉ S → deathTime c = 0
  rate_nonneg : ∀ u v t, 0 ≤ rate u v t
  rate_adj : ∀ u v t, ¬ mooreAdj u v → rate u v t = 0
  rate_before_empty : ∀ u v t, t < deathTime u → rate u v t = 0
  rate_after_death : ∀ u v t, deathTime v < t → rate u v t = 0
  worker_capacity : ∀ u t, ∑ v ∈ mooreNeighbors u, rate u v t ≤ 1
  rate_integrable : ∀ u v, IntervalIntegrable (rate u v) volume 0 (deathTime v)
  tree_completed : ∀ v ∈ S,
    ∫ t in (0 : ℝ)..(deathTime v), (∑ u ∈ mooreNeighbors v, rate u v t) = 1

/-- The makespan of a schedule on a finite tree set `S`: the maximum death time over `S`. -/
noncomputable def makespan {S : Finset Cell} (sched : ValidSchedule S) : ℝ :=
  if h : S.Nonempty then S.sup' h sched.deathTime else 0

private lemma deathTime_le_makespan {S : Finset Cell} (sched : ValidSchedule S) {v : Cell} (hv : v ∈ S) :
    sched.deathTime v ≤ makespan sched := by
  have hne : S.Nonempty := ⟨v, hv⟩
  simp only [makespan, dif_pos hne]
  exact Finset.le_sup' sched.deathTime hv

private lemma makespan_nonneg {S : Finset Cell} (sched : ValidSchedule S) : 0 ≤ makespan sched := by
  by_cases h : S.Nonempty
  · rcases h with ⟨v, hv⟩
    exact le_trans (sched.deathTime_nonneg v) (deathTime_le_makespan sched hv)
  · simp [makespan, h]

/-- The optimal tree-cutting makespan `T(S)` is the infimum of makespans over all valid schedules. -/
noncomputable def optTime (S : Finset Cell) : ℝ :=
  sInf { T : ℝ | ∃ sched : ValidSchedule S, makespan sched ≤ T }

/-- Optimal cutting time `T(m × n)` for an `m × n` rectangular block of trees. -/
noncomputable def T_rect (m n : ℕ) : ℝ :=
  optTime (rectGrid m n)

/-- Optimal cutting time `T(n × n)` for an `n × n` square block of trees. -/
noncomputable def T_square (n : ℕ) : ℝ :=
  optTime (squareGrid n)

private lemma optTime_bddBelow (S : Finset Cell) :
    BddBelow { T : ℝ | ∃ sched : ValidSchedule S, makespan sched ≤ T } := by
  refine ⟨0, ?_⟩
  rintro T ⟨sched, hT⟩
  exact le_trans (makespan_nonneg sched) hT

/-- Any valid schedule with makespan `≤ M` gives an upper bound `optTime S ≤ M`. -/
lemma optTime_le_of_schedule {S : Finset Cell} (sched : ValidSchedule S) {M : ℝ}
    (hM : makespan sched ≤ M) : optTime S ≤ M :=
  csInf_le (optTime_bddBelow S) ⟨sched, hM⟩

/-- Any lower bound `L` valid for every schedule of `S` gives `L ≤ optTime S` (provided a schedule exists). -/
lemma le_optTime_of_forall {S : Finset Cell} {L : ℝ}
    (hex : Nonempty (ValidSchedule S))
    (hL : ∀ sched : ValidSchedule S, L ≤ makespan sched) :
    L ≤ optTime S := by
  rcases hex with ⟨s0⟩
  have hne : { T : ℝ | ∃ sched : ValidSchedule S, makespan sched ≤ T }.Nonempty :=
    ⟨makespan s0, s0, le_rfl⟩
  refine le_csInf hne ?_
  rintro T ⟨sched, hT⟩
  exact le_trans (hL sched) hT

/-- A Moore neighbor `u` of a tree `v` cuts it at rate at most `1`, since `u`'s total rate is at most `1`. -/
lemma rate_le_one_of_mem_mooreNeighbors {S : Finset Cell} (sched : ValidSchedule S) {u v : Cell}
    (t : ℝ) (hu : u ∈ mooreNeighbors v) : sched.rate u v t ≤ 1 := by
  have hv_in : v ∈ mooreNeighbors u :=
    (mem_mooreNeighbors_iff u v).2 (mooreAdj_symm ((mem_mooreNeighbors_iff v u).1 hu))
  have hsingle : sched.rate u v t ≤ ∑ w ∈ mooreNeighbors u, sched.rate u w t :=
    Finset.single_le_sum (fun w _ => sched.rate_nonneg u w t) hv_in
  exact le_trans hsingle (sched.worker_capacity u t)

/-- At most `8` Moore neighbors of a tree cut it, each at rate at most `1`. -/
lemma sum_rate_le_eight {S : Finset Cell} (sched : ValidSchedule S) (v : Cell) (t : ℝ) :
    ∑ u ∈ mooreNeighbors v, sched.rate u v t ≤ 8 := by
  calc ∑ u ∈ mooreNeighbors v, sched.rate u v t
      ≤ ∑ _u ∈ mooreNeighbors v, (1 : ℝ) :=
        Finset.sum_le_sum (fun u hu => rate_le_one_of_mem_mooreNeighbors sched t hu)
    _ = 8 := by rw [Finset.sum_const, card_mooreNeighbors, nsmul_eq_mul, mul_one]; norm_num

/--
Every tree in a valid schedule requires at least `1/8` time to be cut, because at most 8 Moore
neighbors can cut it, each at rate at most `1`.
-/
lemma one_eighth_le_deathTime {S : Finset Cell} (sched : ValidSchedule S) {v : Cell} (hv : v ∈ S) :
    (1 : ℝ) / 8 ≤ sched.deathTime v := by
  have hcomp := sched.tree_completed v hv
  have hfun : (fun t => ∑ u ∈ mooreNeighbors v, sched.rate u v t)
      = ∑ u ∈ mooreNeighbors v, sched.rate u v := by
    funext t
    rw [Finset.sum_apply]
  have hint : IntervalIntegrable (fun t => ∑ u ∈ mooreNeighbors v, sched.rate u v t)
      volume 0 (sched.deathTime v) := by
    rw [hfun]
    exact IntervalIntegrable.sum _ (fun u _ => sched.rate_integrable u v)
  have hbound :
      ∫ t in (0 : ℝ)..(sched.deathTime v), (∑ u ∈ mooreNeighbors v, sched.rate u v t)
        ≤ ∫ _t in (0 : ℝ)..(sched.deathTime v), (8 : ℝ) :=
    intervalIntegral.integral_mono_on (sched.deathTime_nonneg v) hint intervalIntegrable_const
      (fun t _ => sum_rate_le_eight sched v t)
  rw [hcomp, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hbound
  linarith

/--
**Small-Case Benchmark (`1 × 1`)**: A single tree is cut in exact time `T(1 × 1) = 1/8`
by all 8 of its exterior Moore neighbors cutting simultaneously at rate `1`.
-/
theorem T_rect_one_one : T_rect 1 1 = 1 / 8 := by
  have hS : rectGrid 1 1 = {(0, 0)} := by
    ext c
    simp only [mem_rectGrid, Finset.mem_singleton, Prod.ext_iff]
    omega
  let sched1 : ValidSchedule (rectGrid 1 1) :=
    { deathTime := fun c => if c = (0, 0) then 1 / 8 else 0
      rate := fun u v t =>
        if mooreAdj u v ∧ v = (0, 0) ∧ 0 ≤ t ∧ t ≤ 1 / 8 then 1 else 0
      deathTime_nonneg := by intro c; split_ifs <;> norm_num
      deathTime_ext := by
        intro c hc
        rw [hS, Finset.mem_singleton] at hc
        simp [hc]
      rate_nonneg := by intro u v t; split_ifs <;> norm_num
      rate_adj := by intro u v t h; simp [h]
      rate_before_empty := by
        intro u v t ht
        split_ifs with h
        · rcases h with ⟨hadj, rfl, ht0, _⟩
          have hu : u ≠ (0, 0) := hadj.1
          simp [hu] at ht
          linarith
        · rfl
      rate_after_death := by
        intro u v t ht
        split_ifs with h
        · rcases h with ⟨_, rfl, _, ht8⟩
          simp at ht
          linarith
        · rfl
      worker_capacity := by
        intro u t
        by_cases hu : (0, 0) ∈ mooreNeighbors u
        · rw [Finset.sum_eq_single_of_mem (0, 0) hu]
          · split_ifs <;> norm_num
          · intro b _ hb
            simp [hb]
        · have h0 : ∀ v ∈ mooreNeighbors u,
              (if mooreAdj u v ∧ v = (0, 0) ∧ 0 ≤ t ∧ t ≤ 1 / 8 then (1 : ℝ) else 0) = 0 := by
            intro v hv
            split_ifs with h
            · exact absurd (h.2.1 ▸ hv) hu
            · rfl
          rw [Finset.sum_eq_zero h0]; norm_num
      rate_integrable := by
        intro u v
        by_cases h : mooreAdj u v ∧ v = (0, 0)
        · rcases h with ⟨hadj, rfl⟩
          simp only [ite_true]
          refine (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (1 / 8)).congr ?_
          intro t ht
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at ht
          simp only [hadj, true_and, and_true, ht.1.le, ht.2, ite_true]
        · have h0 : (fun t : ℝ => if mooreAdj u v ∧ v = (0, 0) ∧ 0 ≤ t ∧ t ≤ 1 / 8 then (1 : ℝ) else 0) = 0 := by
            funext t
            exact if_neg (fun hc => h ⟨hc.1, hc.2.1⟩)
          rw [h0]; exact intervalIntegrable_const
      tree_completed := by
        intro v hv
        rw [hS, Finset.mem_singleton] at hv
        subst hv
        simp only [ite_true]
        have heq : EqOn (fun t : ℝ => ∑ u ∈ mooreNeighbors (0, 0),
              if mooreAdj u (0, 0) ∧ True ∧ 0 ≤ t ∧ t ≤ 1 / 8 then (1 : ℝ) else 0)
            (fun _ => (8 : ℝ)) (uIcc 0 (1 / 8)) := by
          intro t ht
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at ht
          have hsum : ∑ u ∈ mooreNeighbors (0, 0),
              (if mooreAdj u (0, 0) ∧ True ∧ 0 ≤ t ∧ t ≤ 1 / 8 then (1 : ℝ) else 0)
              = ∑ _u ∈ mooreNeighbors (0, 0), (1 : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro u hu
            have hadj : mooreAdj u (0, 0) := mooreAdj_symm ((mem_mooreNeighbors_iff (0, 0) u).1 hu)
            exact if_pos ⟨hadj, trivial, ht.1, ht.2⟩
          show ∑ u ∈ mooreNeighbors (0, 0),
              (if mooreAdj u (0, 0) ∧ True ∧ 0 ≤ t ∧ t ≤ 1 / 8 then (1 : ℝ) else 0) = 8
          rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, card_mooreNeighbors]
          norm_num
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
        norm_num }
  apply le_antisymm
  · refine optTime_le_of_schedule sched1 ?_
    have hne : (rectGrid 1 1).Nonempty := by rw [hS]; exact Finset.singleton_nonempty _
    simp [makespan, hne, hS, sched1]
  · refine le_optTime_of_forall ⟨sched1⟩ ?_
    intro sched
    have h0 : (0, 0) ∈ rectGrid 1 1 := by rw [hS]; exact Finset.mem_singleton_self _
    exact le_trans (one_eighth_le_deathTime sched h0) (deathTime_le_makespan sched h0)

end TreeCutting
