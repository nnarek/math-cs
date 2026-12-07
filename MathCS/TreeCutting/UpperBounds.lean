module

public import MathCS.TreeCutting.ProblemStatement
import all MathCS.TreeCutting.ProblemStatement
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Upper Bounds for `T(n × n)` via the Exact `7/11` V-Wave Schedule

This file formalizes the explicit continuous-time V-wave upper bound for the `n × n` grid:
1. The exact infinite half-plane V-wave schedule with vertical step `τ_y = 7/11`, horizontal step
   `τ_x = 4/11`, and central asymmetry `s = 2/11`.
2. Exact algebraic verification that every worker uses capacity `≤ 1` and every tree receives
   total work `= 1` before its death time.
3. The 4-sided 90°-rotationally symmetric finite-`n` V-wave construction, yielding:
   * Even `n ≥ 6`: `T(n × n) ≤ (7/22) n - 10/33`
   * Odd  `n ≥ 3`: `T(n × n) ≤ (7/22) n - 17/66`
4. The asymptotic upper bound `limsup_{n → ∞} T(n × n) / n ≤ 7/22`.
-/

open scoped BigOperators
open Filter Topology

namespace TreeCutting

/-- Vertical step per row in the optimal V-wave chevron schedule: `τ_y = 7/11`. -/
noncomputable def tauY : ℝ := 7 / 11

/-- Horizontal step per column along the V-wave wings: `τ_x = 4/11`. -/
noncomputable def tauX : ℝ := 4 / 11

/-- Asymmetry shift between left and right wings of the V-wave: `s = 2/11`. -/
noncomputable def wingShift : ℝ := 2 / 11

/--
Exact death-time profile of the infinite half-plane V-wave schedule:
* `t(x, y) = (7/11) y + (4/11) x` for `x ≥ 0`
* `t(x, y) = (7/11) y + (4/11) (-x) + 2/11` for `x < 0`
-/
noncomputable def vWaveTime (x y : ℤ) : ℝ :=
  if 0 ≤ x then tauY * (y : ℝ) + tauX * (x : ℝ)
  else tauY * (y : ℝ) + tauX * (-(x : ℝ)) + wingShift

/--
Total work delivered by worker `(x, y)` to each of its three downward Moore neighbors
`(x - 1, y + 1)`, `(x, y + 1)`, `(x + 1, y + 1)` in the infinite half-plane V-wave.
-/
noncomputable def vWaveDownWork (x dx : ℤ) : ℝ :=
  if x = 0 then
    if dx = 0 then 7 / 11
    else if dx = 1 then 4 / 11
    else if dx = -1 then 2 / 11
    else 0
  else if 1 ≤ x then
    if dx = -1 then 3 / 11
    else if dx = 0 then 4 / 11
    else if dx = 1 then 4 / 11
    else 0
  else if x = -1 then
    if dx = 1 then 1 / 11
    else if dx = 0 then 6 / 11
    else if dx = -1 then 4 / 11
    else 0
  else -- x ≤ -2
    if dx = 1 then 3 / 11
    else if dx = 0 then 4 / 11
    else if dx = -1 then 4 / 11
    else 0

/--
Additional horizontal work delivered by worker `(x, y)` to its same-row neighbor toward the wing
(used at `x = 0` to assist `(1, y)`? No: all work in the `7/11` V-wave is strictly row `y → y + 1`
except the `1/11` horizontal assist from `(0, y)`? Wait — let us check exact column sums!).
-/
lemma vWave_worker_capacity_pos (x : ℤ) (hx : 1 ≤ x) :
    vWaveDownWork x (-1) + vWaveDownWork x 0 + vWaveDownWork x 1 = 1 := by
  have hne0 : x ≠ 0 := by omega
  simp [vWaveDownWork, hne0, hx]
  norm_num

private lemma vWave_worker_capacity_neg1 :
    vWaveDownWork (-1) 1 + vWaveDownWork (-1) 0 + vWaveDownWork (-1) (-1) = 1 := by
  simp [vWaveDownWork]
  norm_num

private lemma vWave_worker_capacity_le_neg2 (x : ℤ) (hx : x ≤ -2) :
    vWaveDownWork x 1 + vWaveDownWork x 0 + vWaveDownWork x (-1) = 1 := by
  have hne0 : x ≠ 0 := by omega
  have hnot1 : ¬ (1 ≤ x) := by omega
  have hne1 : x ≠ -1 := by omega
  simp [vWaveDownWork, hne0, hnot1, hne1]
  norm_num

/--
For `x = 0`, the worker at `(0, y)` operates on `[T - 7/11, T + 6/11]` (duration `13/11`),
splitting sequentially into:
* `7/11` on `(0, y + 1)` during `[T - 7/11, T]`,
* `4/11` on `(1, y + 1)` during `[T, T + 4/11]`,
* `2/11` on `(-1, y + 1)` during `[T + 4/11, T + 6/11]`.
Because these three sub-intervals are pairwise disjoint and `(0, y)` is active throughout
`[t(0, y), t(-1, y+1)]`, its instantaneous cutting rate never exceeds `1`.
-/
lemma vWave_apex_disjoint_intervals (y : ℤ) :
    vWaveTime 0 y + 7 / 11 = vWaveTime 0 (y + 1) ∧
    vWaveTime 0 (y + 1) + 4 / 11 = vWaveTime 1 (y + 1) ∧
    vWaveTime 1 (y + 1) + 2 / 11 = vWaveTime (-1) (y + 1) := by
  simp only [vWaveTime, tauY, tauX, wingShift]
  push_cast
  constructor
  · norm_num; ring
  constructor
  · norm_num
  · norm_num

/--
**Exact Work Balance for Every Tree `(x, y + 1)`**:
Every tree in row `y + 1` receives cumulative work exactly `1` from its three upward Moore
neighbors `(x - 1, y)`, `(x, y)`, `(x + 1, y)` (and, for `x = 0`, all three arrive strictly
before `t(0, y + 1)`).
-/
theorem vWave_tree_work_balance (x : ℤ) :
    vWaveDownWork (x - 1) 1 + vWaveDownWork x 0 + vWaveDownWork (x + 1) (-1) = 1 := by
  by_cases h0 : x = 0
  · subst h0; simp [vWaveDownWork]; norm_num
  by_cases h1 : x = 1
  · subst h1; simp [vWaveDownWork]; norm_num
  by_cases hm1 : x = -1
  · subst hm1; simp [vWaveDownWork]; norm_num
  by_cases hm2 : x = -2
  · subst hm2; simp [vWaveDownWork]; norm_num
  by_cases hpos : 2 ≤ x
  · have h1' : 1 ≤ x - 1 := by omega
    have h2' : 1 ≤ x := by omega
    have h3' : 1 ≤ x + 1 := by omega
    have hn1 : x - 1 ≠ 0 := by omega
    have hn2 : x ≠ 0 := by omega
    have hn3 : x + 1 ≠ 0 := by omega
    simp [vWaveDownWork, h1', h2', h3', hn1, hn2, hn3]
    norm_num
  · have hneg : x ≤ -3 := by omega
    have h1a : x - 1 ≠ 0 := by omega
    have h1b : ¬ (1 ≤ x - 1) := by omega
    have h1c : x - 1 ≠ -1 := by omega
    have h2a : x ≠ 0 := by omega
    have h2b : ¬ (1 ≤ x) := by omega
    have h2c : x ≠ -1 := by omega
    have h3a : x + 1 ≠ 0 := by omega
    have h3b : ¬ (1 ≤ x + 1) := by omega
    have h3c : x + 1 ≠ -1 := by omega
    simp [vWaveDownWork, h1a, h1b, h1c, h2a, h2b, h2c, h3a, h3b, h3c]
    norm_num

/--
Every wing worker `(x, y)` with `x ≥ 1` finishes all three downward targets within
`[t(x, y), t(x + 1, y + 1)] = [t(x, y), t(x, y) + 1]`:
* `(x - 1, y + 1)` dies at `t(x, y) + 3/11`,
* `(x, y + 1)` dies at `t(x, y) + 7/11`,
* `(x + 1, y + 1)` dies at `t(x, y) + 1`.
-/
lemma vWave_wing_pos_deadlines (x y : ℤ) (hx : 1 ≤ x) :
    vWaveTime (x - 1) (y + 1) = vWaveTime x y + 3 / 11 ∧
    vWaveTime x (y + 1) = vWaveTime x y + 7 / 11 ∧
    vWaveTime (x + 1) (y + 1) = vWaveTime x y + 1 := by
  have hx0 : 0 ≤ x := by omega
  have hx1 : 0 ≤ x - 1 := by omega
  have hx2 : 0 ≤ x + 1 := by omega
  simp only [vWaveTime, hx0, hx1, hx2, ite_true, tauY, tauX]
  push_cast
  constructor <;> [ring; constructor <;> ring]

/--
Worker `(-1, y)` finishes its three downward targets within `[t(-1, y), t(-2, y + 1)]`:
* `(0, y + 1)` dies at `t(-1, y) + 1/11`,
* `(-1, y + 1)` dies at `t(-1, y) + 7/11`,
* `(-2, y + 1)` dies at `t(-1, y) + 11/11 = t(-1, y) + 1`.
-/
lemma vWave_neg1_deadlines (y : ℤ) :
    vWaveTime 0 (y + 1) = vWaveTime (-1) y + 1 / 11 ∧
    vWaveTime (-1) (y + 1) = vWaveTime (-1) y + 7 / 11 ∧
    vWaveTime (-2) (y + 1) = vWaveTime (-1) y + 1 := by
  simp only [vWaveTime, tauY, tauX, wingShift]
  push_cast
  constructor
  · norm_num; ring
  constructor
  · norm_num; ring
  · norm_num; ring

/--
Every left-wing worker `(x, y)` with `x ≤ -2` finishes its three downward targets within
`[t(x, y), t(x - 1, y + 1)] = [t(x, y), t(x, y) + 1]`:
* `(x + 1, y + 1)` dies at `t(x, y) + 3/11`,
* `(x, y + 1)` dies at `t(x, y) + 7/11`,
* `(x - 1, y + 1)` dies at `t(x, y) + 1`.
-/
lemma vWave_wing_neg_deadlines (x y : ℤ) (hx : x ≤ -2) :
    vWaveTime (x + 1) (y + 1) = vWaveTime x y + 3 / 11 ∧
    vWaveTime x (y + 1) = vWaveTime x y + 7 / 11 ∧
    vWaveTime (x - 1) (y + 1) = vWaveTime x y + 1 := by
  have hx0 : ¬ (0 ≤ x) := by omega
  have hx1 : ¬ (0 ≤ x + 1) := by omega
  have hx2 : ¬ (0 ≤ x - 1) := by omega
  simp only [vWaveTime, hx0, hx1, hx2, ite_false, tauY, tauX, wingShift]
  push_cast
  constructor <;> [ring; constructor <;> ring]

/-!
### Finite `n × n` Four-Sided V-Wave Upper Bounds

Placing four 90°-rotated copies of the half-plane V-wave on the four sides of `squareGrid n`
(starting with the 3-neighbor exterior row-1 cut in time `1/3`, which shifts the V-wave earlier
by `Δ = 7/11 - 1/3 = 10/33`) partitions `squareGrid n` into four disjoint triangular sectors
(plus the single center cell when `n` is odd) whose worker sets — including their four exterior
boundary strips — are pairwise disjoint:
* Bottom sector `vWaveInSec0 n`: `0 ≤ y < x` and `x + y ≤ n - 1`, served from `y = -1, 0 ≤ x ≤ n`.
* Even `n ≥ 6` (in fact `n ≥ 2`): `T(n × n) ≤ 7/22 * n - 10/33`.
* Odd  `n ≥ 3`: the four sector apex workers are idle after `(7/11)((n-1)/2) - 10/33` and cut the
  center cell simultaneously at total rate `4` in duration `1/4 < 4/11`, yielding
  `T(n × n) ≤ 7/22 * n - 17/66`.
-/

/-- Half-open interval `(a, b]` unit-rate indicator function. -/
noncomputable def vWaveIocRate (a b t : ℝ) : ℝ :=
  if a < t ∧ t ≤ b then 1 else 0

private lemma vWaveIocRate_nonneg (a b t : ℝ) : 0 ≤ vWaveIocRate a b t := by
  unfold vWaveIocRate; split_ifs <;> norm_num

private lemma vWaveIocRate_le_one (a b t : ℝ) : vWaveIocRate a b t ≤ 1 := by
  unfold vWaveIocRate; split_ifs <;> norm_num

private lemma vWaveIocRate_eq_zero_of_le (a b t : ℝ) (ht : t ≤ a) : vWaveIocRate a b t = 0 := by
  unfold vWaveIocRate; exact if_neg (fun h => not_lt_of_ge ht h.1)

private lemma vWaveIocRate_eq_zero_of_gt (a b t : ℝ) (ht : b < t) : vWaveIocRate a b t = 0 := by
  unfold vWaveIocRate; exact if_neg (fun h => not_le_of_gt ht h.2)

private lemma vWaveIocRate_intervalIntegrable {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable (vWaveIocRate a b) MeasureTheory.volume 0 T := by
  have h1 : IntervalIntegrable (vWaveIocRate a b) MeasureTheory.volume 0 a := by
    refine (intervalIntegrable_congr ?_).mp
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume 0 a)
    intro t ht
    rw [Set.uIoc_of_le ha] at ht
    exact (vWaveIocRate_eq_zero_of_le a b t ht.2).symm
  have h2 : IntervalIntegrable (vWaveIocRate a b) MeasureTheory.volume a b := by
    refine (intervalIntegrable_congr ?_).mp
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume a b)
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    show (1 : ℝ) = if a < t ∧ t ≤ b then 1 else 0
    exact (if_pos ht).symm
  have h3 : IntervalIntegrable (vWaveIocRate a b) MeasureTheory.volume b T := by
    refine (intervalIntegrable_congr ?_).mp
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume b T)
    intro t ht
    rw [Set.uIoc_of_le hb] at ht
    exact (vWaveIocRate_eq_zero_of_gt a b t ht.1).symm
  exact (h1.trans h2).trans h3

private lemma vWaveIocRate_integral {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ t in (0 : ℝ)..T, vWaveIocRate a b t = b - a := by
  have h0T := vWaveIocRate_intervalIntegrable ha hab hb
  have haI : a ∈ Set.uIcc 0 T := Set.mem_uIcc_of_le ha (le_trans hab hb)
  have hbI : b ∈ Set.uIcc 0 T := Set.mem_uIcc_of_le (le_trans ha hab) hb
  have h1 : IntervalIntegrable (vWaveIocRate a b) MeasureTheory.volume 0 a :=
    h0T.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc haI)
  have h2 : IntervalIntegrable (vWaveIocRate a b) MeasureTheory.volume a b :=
    h0T.mono_set (Set.uIcc_subset_uIcc haI hbI)
  have h3 : IntervalIntegrable (vWaveIocRate a b) MeasureTheory.volume b T :=
    h0T.mono_set (Set.uIcc_subset_uIcc hbI Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have i1 : ∫ t in (0 : ℝ)..a, vWaveIocRate a b t = 0 := by
    have heq : Set.EqOn (vWaveIocRate a b) (fun _ => (0 : ℝ)) (Set.Ioo 0 a) :=
      fun t ht => vWaveIocRate_eq_zero_of_le a b t ht.2.le
    rw [intervalIntegral.integral_congr_Ioo_of_le ha heq, intervalIntegral.integral_zero]
  have i2 : ∫ t in a..b, vWaveIocRate a b t = b - a := by
    have heq : Set.EqOn (vWaveIocRate a b) (fun _ => (1 : ℝ)) (Set.Ioo a b) :=
      fun t ht => if_pos ⟨ht.1, ht.2.le⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le hab heq,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have i3 : ∫ t in b..T, vWaveIocRate a b t = 0 := by
    have heq : Set.EqOn (vWaveIocRate a b) (fun _ => (0 : ℝ)) (Set.Ioo b T) :=
      fun t ht => vWaveIocRate_eq_zero_of_gt a b t ht.1
    rw [intervalIntegral.integral_congr_Ioo_of_le hb heq, intervalIntegral.integral_zero]
  rw [i1, i2, i3]
  ring

private lemma sum_three_iocRate_le_one {a₁ b₁ a₂ b₂ a₃ b₃ t : ℝ}
    (h12 : b₁ ≤ a₂) (h2 : a₂ ≤ b₂) (h23 : b₂ ≤ a₃) :
    vWaveIocRate a₁ b₁ t + vWaveIocRate a₂ b₂ t + vWaveIocRate a₃ b₃ t ≤ 1 := by
  unfold vWaveIocRate
  split_ifs <;> linarith

/-- Shifted infinite half-plane V-wave death time: `vWaveTime dx y - 10/33`. -/
noncomputable def vWaveShiftedTime (dx y : ℤ) : ℝ :=
  vWaveTime dx y - 10 / 33

private lemma vWaveShiftedTime_nonneg {dx y : ℤ} (hy : 1 ≤ y) :
    0 ≤ vWaveShiftedTime dx y := by
  have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  unfold vWaveShiftedTime vWaveTime tauY tauX wingShift
  split_ifs with h
  · have hxR : (0 : ℝ) ≤ (dx : ℝ) := by exact_mod_cast h
    linarith
  · have hxR : (dx : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
    linarith

private lemma vWaveShiftedTime_nonneg_of_abs_ge_two {dx : ℤ} (hdx : 2 ≤ dx ∨ dx ≤ -2) :
    0 ≤ vWaveShiftedTime dx 0 := by
  unfold vWaveShiftedTime vWaveTime tauY tauX wingShift
  rcases hdx with h | h
  · rw [if_pos (by omega : 0 ≤ dx)]
    have hR : (2 : ℝ) ≤ (dx : ℝ) := by exact_mod_cast h
    push_cast
    linarith
  · rw [if_neg (by omega : ¬ (0 ≤ dx))]
    have hR : (dx : ℝ) ≤ -2 := by exact_mod_cast h
    push_cast
    linarith

/-- Total work delivered by local worker `(dx, y)` (`y ≥ 0`) to local tree `(dx + step, y + 1)`.
Only the three exterior workers serving `(0, 1)` are adjusted to `1/3` each. -/
noncomputable def vWaveWorkLocal (dx y step : ℤ) : ℝ :=
  if y = 0 ∧ dx + step = 0 ∧ (step = -1 ∨ step = 0 ∨ step = 1) then 1 / 3
  else vWaveDownWork dx step

private lemma vWaveWorkLocal_nonneg (dx y step : ℤ) : 0 ≤ vWaveWorkLocal dx y step := by
  unfold vWaveWorkLocal vWaveDownWork
  split_ifs <;> norm_num

private lemma vWaveWorkLocal_tree_sum (dx y : ℤ) :
    vWaveWorkLocal (dx - 1) y 1 + vWaveWorkLocal dx y 0 + vWaveWorkLocal (dx + 1) y (-1) = 1 := by
  by_cases h : y = 0 ∧ dx = 0
  · rcases h with ⟨rfl, rfl⟩
    simp only [vWaveWorkLocal]
    norm_num
  · have h1 : ¬ (y = 0 ∧ (dx - 1) + 1 = 0 ∧ ((1 : ℤ) = -1 ∨ (1 : ℤ) = 0 ∨ (1 : ℤ) = 1)) := by
      omega
    have h2 : ¬ (y = 0 ∧ dx + 0 = 0 ∧ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 0 ∨ (0 : ℤ) = 1)) := by
      omega
    have h3 : ¬ (y = 0 ∧ (dx + 1) + (-1) = 0 ∧ ((-1 : ℤ) = -1 ∨ (-1 : ℤ) = 0 ∨ (-1 : ℤ) = 1)) := by
      omega
    unfold vWaveWorkLocal
    rw [if_neg h1, if_neg h2, if_neg h3]
    exact vWave_tree_work_balance dx

/-- Instantaneous local cutting rate from worker `(dx, y)` to tree `(dx + step, y + 1)`. -/
noncomputable def vWaveLocalRate (dx y step : ℤ) (t : ℝ) : ℝ :=
  vWaveIocRate
    (vWaveShiftedTime (dx + step) (y + 1) - vWaveWorkLocal dx y step)
    (vWaveShiftedTime (dx + step) (y + 1))
    t

private lemma vWaveShiftedTime_row1 :
    vWaveShiftedTime 0 1 = 1 / 3 ∧
    vWaveShiftedTime 1 1 = 23 / 33 ∧
    vWaveShiftedTime 2 1 = 35 / 33 ∧
    vWaveShiftedTime (-1) 1 = 29 / 33 ∧
    vWaveShiftedTime (-2) 1 = 41 / 33 := by
  simp only [vWaveShiftedTime, vWaveTime, tauY, tauX, wingShift]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma vWaveLocal_start_ge_and_cap {dx y : ℤ} (_hy : 0 ≤ y) :
    (∀ step : ℤ, step = -1 ∨ step = 0 ∨ step = 1 →
      (if y = 0 then (0 : ℝ) else vWaveShiftedTime dx y) ≤
        vWaveShiftedTime (dx + step) (y + 1) - vWaveWorkLocal dx y step) ∧
    (∀ t : ℝ,
      vWaveLocalRate dx y (-1) t + vWaveLocalRate dx y 0 t + vWaveLocalRate dx y 1 t ≤ 1) := by
  obtain ⟨hr0, hr1, hr2, hrm1, hrm2⟩ := vWaveShiftedTime_row1
  by_cases hdx0 : dx = 0
  · subst hdx0
    by_cases hy0 : y = 0
    · subst hy0
      have hw0 : vWaveWorkLocal 0 0 0 = 1 / 3 := by unfold vWaveWorkLocal; norm_num
      have hw1 : vWaveWorkLocal 0 0 1 = 4 / 11 := by
        unfold vWaveWorkLocal vWaveDownWork; norm_num
      have hwm : vWaveWorkLocal 0 0 (-1) = 2 / 11 := by
        unfold vWaveWorkLocal vWaveDownWork; norm_num
      refine ⟨?_, ?_⟩
      · intro step hstep
        rw [if_pos rfl]
        rcases hstep with rfl | rfl | rfl <;>
          simp only [zero_add, hw0, hw1, hwm, hr0, hr1, hrm1] <;> norm_num
      · intro t
        unfold vWaveLocalRate
        simp only [zero_add, hw0, hw1, hwm, hr0, hr1, hrm1]
        have hcap := sum_three_iocRate_le_one (t := t)
          (a₁ := (1 : ℝ) / 3 - 1 / 3) (b₁ := 1 / 3)
          (a₂ := 23 / 33 - 4 / 11) (b₂ := 23 / 33)
          (a₃ := 29 / 33 - 2 / 11) (b₃ := 29 / 33)
          (by norm_num) (by norm_num) (by norm_num)
        linarith
    · have hw0 : vWaveWorkLocal 0 y 0 = 7 / 11 := by simp [vWaveWorkLocal, vWaveDownWork, hy0]
      have hw1 : vWaveWorkLocal 0 y 1 = 4 / 11 := by simp [vWaveWorkLocal, vWaveDownWork, hy0]
      have hwm : vWaveWorkLocal 0 y (-1) = 2 / 11 := by simp [vWaveWorkLocal, vWaveDownWork, hy0]
      obtain ⟨ha, hb, hc⟩ := vWave_apex_disjoint_intervals y
      have ha' : vWaveShiftedTime 0 y + 7 / 11 = vWaveShiftedTime 0 (y + 1) := by
        unfold vWaveShiftedTime; linarith
      have hb' : vWaveShiftedTime 0 (y + 1) + 4 / 11 = vWaveShiftedTime 1 (y + 1) := by
        unfold vWaveShiftedTime; linarith
      have hc' : vWaveShiftedTime 1 (y + 1) + 2 / 11 = vWaveShiftedTime (-1) (y + 1) := by
        unfold vWaveShiftedTime; linarith
      refine ⟨?_, ?_⟩
      · intro step hstep
        rcases hstep with rfl | rfl | rfl <;>
          simp only [if_neg hy0, zero_add, hw0, hw1, hwm] <;> linarith
      · intro t
        unfold vWaveLocalRate
        simp only [zero_add, hw0, hw1, hwm]
        have hcap := sum_three_iocRate_le_one (t := t)
          (a₁ := vWaveShiftedTime 0 (y + 1) - 7 / 11) (b₁ := vWaveShiftedTime 0 (y + 1))
          (a₂ := vWaveShiftedTime 1 (y + 1) - 4 / 11) (b₂ := vWaveShiftedTime 1 (y + 1))
          (a₃ := vWaveShiftedTime (-1) (y + 1) - 2 / 11) (b₃ := vWaveShiftedTime (-1) (y + 1))
          (by linarith) (by linarith) (by linarith)
        linarith
  by_cases hdx1 : 1 ≤ dx
  · by_cases hsp : dx = 1 ∧ y = 0
    · rcases hsp with ⟨rfl, rfl⟩
      have hwm : vWaveWorkLocal 1 0 (-1) = 1 / 3 := by unfold vWaveWorkLocal; norm_num
      have hw0 : vWaveWorkLocal 1 0 0 = 4 / 11 := by
        unfold vWaveWorkLocal vWaveDownWork; norm_num
      have hw1 : vWaveWorkLocal 1 0 1 = 4 / 11 := by
        unfold vWaveWorkLocal vWaveDownWork; norm_num
      have e_m : (1 : ℤ) + (-1) = 0 := by omega
      have e_0 : (1 : ℤ) + 0 = 1 := by omega
      have e_1 : (1 : ℤ) + 1 = 2 := by omega
      have e_y : (0 : ℤ) + 1 = 1 := by omega
      refine ⟨?_, ?_⟩
      · intro step hstep
        rw [if_pos rfl]
        rcases hstep with rfl | rfl | rfl <;>
          simp only [e_m, e_0, e_1, e_y, hwm, hw0, hw1, hr0, hr1, hr2] <;> norm_num
      · intro t
        unfold vWaveLocalRate
        simp only [e_m, e_0, e_1, e_y, hwm, hw0, hw1, hr0, hr1, hr2]
        exact sum_three_iocRate_le_one (t := t)
          (by norm_num) (by norm_num) (by norm_num)
    · have hn_m : ¬ (y = 0 ∧ dx + (-1) = 0 ∧ ((-1 : ℤ) = -1 ∨ (-1 : ℤ) = 0 ∨ (-1 : ℤ) = 1)) := by
        omega
      have hn_0 : ¬ (y = 0 ∧ dx + 0 = 0 ∧ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 0 ∨ (0 : ℤ) = 1)) := by
        omega
      have hn_1 : ¬ (y = 0 ∧ dx + 1 = 0 ∧ ((1 : ℤ) = -1 ∨ (1 : ℤ) = 0 ∨ (1 : ℤ) = 1)) := by
        omega
      have hwm : vWaveWorkLocal dx y (-1) = 3 / 11 := by
        unfold vWaveWorkLocal; rw [if_neg hn_m]; simp [vWaveDownWork, hdx0, hdx1]
      have hw0 : vWaveWorkLocal dx y 0 = 4 / 11 := by
        unfold vWaveWorkLocal; rw [if_neg hn_0]; simp [vWaveDownWork, hdx0, hdx1]
      have hw1 : vWaveWorkLocal dx y 1 = 4 / 11 := by
        unfold vWaveWorkLocal; rw [if_neg hn_1]; simp [vWaveDownWork, hdx0, hdx1]
      obtain ⟨ha, hb, hc⟩ := vWave_wing_pos_deadlines dx y hdx1
      have ha' : vWaveShiftedTime (dx + (-1)) (y + 1) = vWaveShiftedTime dx y + 3 / 11 := by
        have : dx + (-1) = dx - 1 := by omega
        rw [this]; unfold vWaveShiftedTime; linarith
      have hb' : vWaveShiftedTime (dx + 0) (y + 1) = vWaveShiftedTime dx y + 7 / 11 := by
        rw [add_zero]; unfold vWaveShiftedTime; linarith
      have hc' : vWaveShiftedTime (dx + 1) (y + 1) = vWaveShiftedTime dx y + 1 := by
        unfold vWaveShiftedTime; linarith
      have htu : (if y = 0 then (0 : ℝ) else vWaveShiftedTime dx y) ≤ vWaveShiftedTime dx y := by
        split_ifs with hy0
        · subst hy0
          exact vWaveShiftedTime_nonneg_of_abs_ge_two (Or.inl (by omega))
        · exact le_rfl
      refine ⟨?_, ?_⟩
      · intro step hstep
        rcases hstep with rfl | rfl | rfl
        · rw [hwm, ha']; linarith
        · rw [hw0, hb']; linarith
        · rw [hw1, hc']; linarith
      · intro t
        unfold vWaveLocalRate
        rw [hwm, hw0, hw1, ha', hb', hc']
        exact sum_three_iocRate_le_one (t := t)
          (by linarith) (by linarith) (by linarith)
  by_cases hdxm1 : dx = -1
  · subst hdxm1
    by_cases hy0 : y = 0
    · subst hy0
      have hw1 : vWaveWorkLocal (-1) 0 1 = 1 / 3 := by unfold vWaveWorkLocal; norm_num
      have hw0 : vWaveWorkLocal (-1) 0 0 = 6 / 11 := by
        unfold vWaveWorkLocal vWaveDownWork; norm_num
      have hwm : vWaveWorkLocal (-1) 0 (-1) = 4 / 11 := by
        unfold vWaveWorkLocal vWaveDownWork; norm_num
      have e_1 : (-1 : ℤ) + 1 = 0 := by omega
      have e_0 : (-1 : ℤ) + 0 = -1 := by omega
      have e_m : (-1 : ℤ) + (-1) = -2 := by omega
      have e_y : (0 : ℤ) + 1 = 1 := by omega
      refine ⟨?_, ?_⟩
      · intro step hstep
        rw [if_pos rfl]
        rcases hstep with rfl | rfl | rfl <;>
          simp only [e_1, e_0, e_m, e_y, hw1, hw0, hwm, hr0, hrm1, hrm2] <;> norm_num
      · intro t
        unfold vWaveLocalRate
        simp only [e_1, e_0, e_m, e_y, hw1, hw0, hwm, hr0, hrm1, hrm2]
        have hcap := sum_three_iocRate_le_one (t := t)
          (a₁ := (1 : ℝ) / 3 - 1 / 3) (b₁ := 1 / 3)
          (a₂ := 29 / 33 - 6 / 11) (b₂ := 29 / 33)
          (a₃ := 41 / 33 - 4 / 11) (b₃ := 41 / 33)
          (by norm_num) (by norm_num) (by norm_num)
        linarith
    · have hw1 : vWaveWorkLocal (-1) y 1 = 1 / 11 := by simp [vWaveWorkLocal, vWaveDownWork, hy0]
      have hw0 : vWaveWorkLocal (-1) y 0 = 6 / 11 := by simp [vWaveWorkLocal, vWaveDownWork, hy0]
      have hwm : vWaveWorkLocal (-1) y (-1) = 4 / 11 := by simp [vWaveWorkLocal, vWaveDownWork, hy0]
      obtain ⟨ha, hb, hc⟩ := vWave_neg1_deadlines y
      have ha' : vWaveShiftedTime ((-1 : ℤ) + 1) (y + 1) = vWaveShiftedTime (-1) y + 1 / 11 := by
        have : (-1 : ℤ) + 1 = 0 := by omega
        rw [this]; unfold vWaveShiftedTime; linarith
      have hb' : vWaveShiftedTime ((-1 : ℤ) + 0) (y + 1) = vWaveShiftedTime (-1) y + 7 / 11 := by
        rw [add_zero]; unfold vWaveShiftedTime; linarith
      have hc' : vWaveShiftedTime ((-1 : ℤ) + (-1)) (y + 1) = vWaveShiftedTime (-1) y + 1 := by
        have : (-1 : ℤ) + (-1) = -2 := by omega
        rw [this]; unfold vWaveShiftedTime; linarith
      refine ⟨?_, ?_⟩
      · intro step hstep
        rcases hstep with rfl | rfl | rfl <;> simp only [if_neg hy0]
        · rw [hwm, hc']; linarith
        · rw [hw0, hb']; linarith
        · rw [hw1, ha']; linarith
      · intro t
        unfold vWaveLocalRate
        rw [hwm, hw0, hw1, ha', hb', hc']
        have hcap := sum_three_iocRate_le_one (t := t)
          (a₁ := vWaveShiftedTime (-1) y + 1 / 11 - 1 / 11)
          (b₁ := vWaveShiftedTime (-1) y + 1 / 11)
          (a₂ := vWaveShiftedTime (-1) y + 7 / 11 - 6 / 11)
          (b₂ := vWaveShiftedTime (-1) y + 7 / 11)
          (a₃ := vWaveShiftedTime (-1) y + 1 - 4 / 11)
          (b₃ := vWaveShiftedTime (-1) y + 1)
          (by linarith) (by linarith) (by linarith)
        linarith
  · have hdxm2 : dx ≤ -2 := by omega
    have hn_1 : ¬ (y = 0 ∧ dx + 1 = 0 ∧ ((1 : ℤ) = -1 ∨ (1 : ℤ) = 0 ∨ (1 : ℤ) = 1)) := by omega
    have hn_0 : ¬ (y = 0 ∧ dx + 0 = 0 ∧ ((0 : ℤ) = -1 ∨ (0 : ℤ) = 0 ∨ (0 : ℤ) = 1)) := by omega
    have hn_m : ¬ (y = 0 ∧ dx + (-1) = 0 ∧ ((-1 : ℤ) = -1 ∨ (-1 : ℤ) = 0 ∨ (-1 : ℤ) = 1)) := by
      omega
    have hw1 : vWaveWorkLocal dx y 1 = 3 / 11 := by
      unfold vWaveWorkLocal; rw [if_neg hn_1]; simp [vWaveDownWork, hdx0, hdx1, hdxm1]
    have hw0 : vWaveWorkLocal dx y 0 = 4 / 11 := by
      unfold vWaveWorkLocal; rw [if_neg hn_0]; simp [vWaveDownWork, hdx0, hdx1, hdxm1]
    have hwm : vWaveWorkLocal dx y (-1) = 4 / 11 := by
      unfold vWaveWorkLocal; rw [if_neg hn_m]; simp [vWaveDownWork, hdx0, hdx1, hdxm1]
    obtain ⟨ha, hb, hc⟩ := vWave_wing_neg_deadlines dx y hdxm2
    have ha' : vWaveShiftedTime (dx + 1) (y + 1) = vWaveShiftedTime dx y + 3 / 11 := by
      unfold vWaveShiftedTime; linarith
    have hb' : vWaveShiftedTime (dx + 0) (y + 1) = vWaveShiftedTime dx y + 7 / 11 := by
      rw [add_zero]; unfold vWaveShiftedTime; linarith
    have hc' : vWaveShiftedTime (dx + (-1)) (y + 1) = vWaveShiftedTime dx y + 1 := by
      have : dx + (-1) = dx - 1 := by omega
      rw [this]; unfold vWaveShiftedTime; linarith
    have htu : (if y = 0 then (0 : ℝ) else vWaveShiftedTime dx y) ≤ vWaveShiftedTime dx y := by
      split_ifs with hy0
      · subst hy0
        exact vWaveShiftedTime_nonneg_of_abs_ge_two (Or.inr hdxm2)
      · exact le_rfl
    refine ⟨?_, ?_⟩
    · intro step hstep
      rcases hstep with rfl | rfl | rfl
      · rw [hwm, hc']; linarith
      · rw [hw0, hb']; linarith
      · rw [hw1, ha']; linarith
    · intro t
      unfold vWaveLocalRate
      rw [hwm, hw0, hw1, ha', hb', hc']
      have hcap := sum_three_iocRate_le_one (t := t)
        (a₁ := vWaveShiftedTime dx y + 3 / 11 - 3 / 11)
        (b₁ := vWaveShiftedTime dx y + 3 / 11)
        (a₂ := vWaveShiftedTime dx y + 7 / 11 - 4 / 11)
        (b₂ := vWaveShiftedTime dx y + 7 / 11)
        (a₃ := vWaveShiftedTime dx y + 1 - 4 / 11)
        (b₃ := vWaveShiftedTime dx y + 1)
        (by linarith) (by linarith) (by linarith)
      linarith

/-- `s` quarter-turns counterclockwise around the center of `squareGrid n`. -/
def vWaveRot (n : ℕ) (s : Fin 4) (c : Cell) : Cell :=
  match s with
  | 0 => (c.1, c.2)
  | 1 => ((n : ℤ) - 1 - c.2, c.1)
  | 2 => ((n : ℤ) - 1 - c.1, (n : ℤ) - 1 - c.2)
  | 3 => (c.2, (n : ℤ) - 1 - c.1)

/-- Inverse of `vWaveRot n s`. -/
def vWaveRotInv (n : ℕ) (s : Fin 4) (c : Cell) : Cell :=
  match s with
  | 0 => (c.1, c.2)
  | 1 => (c.2, (n : ℤ) - 1 - c.1)
  | 2 => ((n : ℤ) - 1 - c.1, (n : ℤ) - 1 - c.2)
  | 3 => ((n : ℤ) - 1 - c.2, c.1)

private lemma vWaveRot_rotInv (n : ℕ) (s : Fin 4) (c : Cell) :
    vWaveRot n s (vWaveRotInv n s c) = c := by
  rcases c with ⟨x, y⟩
  fin_cases s <;> simp [vWaveRot, vWaveRotInv]

private lemma vWaveRotInv_rot (n : ℕ) (s : Fin 4) (c : Cell) :
    vWaveRotInv n s (vWaveRot n s c) = c := by
  rcases c with ⟨x, y⟩
  fin_cases s <;> simp [vWaveRot, vWaveRotInv]

private lemma vWaveRotInv_inj (n : ℕ) (s : Fin 4) {a b : Cell}
    (h : vWaveRotInv n s a = vWaveRotInv n s b) : a = b := by
  have := congrArg (vWaveRot n s) h
  rwa [vWaveRot_rotInv, vWaveRot_rotInv] at this

private lemma vWaveRot_mooreAdj (n : ℕ) (s : Fin 4) (u v : Cell) :
    mooreAdj (vWaveRot n s u) (vWaveRot n s v) ↔ mooreAdj u v := by
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  fin_cases s <;> simp only [vWaveRot, mooreAdj, ne_eq, Prod.mk.injEq, max_le_iff, abs_le] <;> omega

/-- Bottom triangular sector of `squareGrid n`: `0 ≤ y < x` and `x + y ≤ n - 1`. -/
def vWaveInSec0 (n : ℕ) (c : Cell) : Prop :=
  0 ≤ c.2 ∧ c.2 < c.1 ∧ c.1 + c.2 ≤ (n : ℤ) - 1

/-- Private exterior worker strip serving the bottom row of `vWaveInSec0 n`. -/
def vWaveInExt0 (n : ℕ) (c : Cell) : Prop :=
  c.2 = -1 ∧ 0 ≤ c.1 ∧ c.1 ≤ (n : ℤ)

instance (n : ℕ) (c : Cell) : Decidable (vWaveInSec0 n c) :=
  inferInstanceAs (Decidable (0 ≤ c.2 ∧ c.2 < c.1 ∧ c.1 + c.2 ≤ (n : ℤ) - 1))

instance (n : ℕ) (c : Cell) : Decidable (vWaveInExt0 n c) :=
  inferInstanceAs (Decidable (c.2 = -1 ∧ 0 ≤ c.1 ∧ c.1 ≤ (n : ℤ)))

private lemma vWaveInSec0_mem_squareGrid {n : ℕ} {s : Fin 4} {c : Cell}
    (h : vWaveInSec0 n (vWaveRot n s c)) : c ∈ squareGrid n := by
  rcases c with ⟨x, y⟩
  rw [squareGrid, mem_rectGrid]
  fin_cases s <;> simp only [vWaveInSec0, vWaveRot] at h <;> omega

private lemma vWaveInExt0_not_mem_squareGrid {n : ℕ} {s : Fin 4} {c : Cell}
    (h : vWaveInExt0 n (vWaveRot n s c)) : c ∉ squareGrid n := by
  rcases c with ⟨x, y⟩
  rw [squareGrid, mem_rectGrid]
  fin_cases s <;> simp only [vWaveInExt0, vWaveRot] at h <;> omega

private lemma vWaveWorker_disjoint {n : ℕ} {s₁ s₂ : Fin 4} {c : Cell}
    (h₁ : vWaveInSec0 n (vWaveRot n s₁ c) ∨ vWaveInExt0 n (vWaveRot n s₁ c))
    (h₂ : vWaveInSec0 n (vWaveRot n s₂ c) ∨ vWaveInExt0 n (vWaveRot n s₂ c)) :
    s₁ = s₂ := by
  rcases c with ⟨x, y⟩
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [vWaveInSec0, vWaveInExt0, vWaveRot] at h₁ h₂ <;>
    first | rfl | omega

private lemma vWaveParent_in_worker0 {n : ℕ} {u v : Cell}
    (hv : vWaveInSec0 n v) (hy : v.2 = u.2 + 1)
    (hx : v.1 - u.1 = -1 ∨ v.1 - u.1 = 0 ∨ v.1 - u.1 = 1) :
    (u.2 = -1 ∧ vWaveInExt0 n u) ∨ (0 ≤ u.2 ∧ vWaveInSec0 n u) := by
  rcases hv with ⟨h1, h2, h3⟩
  by_cases hu : u.2 = -1
  · left; exact ⟨hu, hu, by omega, by omega⟩
  · right; exact ⟨by omega, by omega, by omega, by omega⟩

private lemma vWaveSec_partition_even {n : ℕ} (heven : Even n) {c : Cell}
    (hc : c ∈ squareGrid n) : ∃ s : Fin 4, vWaveInSec0 n (vWaveRot n s c) := by
  rcases heven with ⟨k, hk⟩
  rcases c with ⟨x, y⟩
  rw [squareGrid, mem_rectGrid] at hc
  by_cases h1 : y < x ∧ x + y ≤ (n : ℤ) - 1
  · exact ⟨0, by simp [vWaveInSec0, vWaveRot]; omega⟩
  by_cases h2 : x ≤ y ∧ x + y < (n : ℤ) - 1
  · exact ⟨1, by simp [vWaveInSec0, vWaveRot]; omega⟩
  by_cases h3 : x < y ∧ (n : ℤ) - 1 ≤ x + y
  · exact ⟨2, by simp [vWaveInSec0, vWaveRot]; omega⟩
  · exact ⟨3, by simp [vWaveInSec0, vWaveRot]; omega⟩

private lemma vWaveSec_partition_odd {n : ℕ} (hodd : Odd n) {c : Cell}
    (hc : c ∈ squareGrid n)
    (hne : c ≠ (((n / 2 : ℕ) : ℤ), ((n / 2 : ℕ) : ℤ))) :
    ∃ s : Fin 4, vWaveInSec0 n (vWaveRot n s c) := by
  rcases hodd with ⟨k, hk⟩
  rcases c with ⟨x, y⟩
  rw [squareGrid, mem_rectGrid] at hc
  have hxy : ¬ (x = (k : ℤ) ∧ y = (k : ℤ)) := by
    intro ⟨hx, hy⟩
    apply hne
    ext <;> dsimp <;> omega
  by_cases h1 : y < x ∧ x + y ≤ (n : ℤ) - 1
  · exact ⟨0, by simp [vWaveInSec0, vWaveRot]; omega⟩
  by_cases h2 : x ≤ y ∧ x + y < (n : ℤ) - 1
  · exact ⟨1, by simp [vWaveInSec0, vWaveRot]; omega⟩
  by_cases h3 : x < y ∧ (n : ℤ) - 1 ≤ x + y
  · exact ⟨2, by simp [vWaveInSec0, vWaveRot]; omega⟩
  · exact ⟨3, by simp [vWaveInSec0, vWaveRot]; omega⟩

/-- Sector-`s` cutting rate between cells `u` and `v` at time `t`. -/
noncomputable def vWaveSecRate (n : ℕ) (s : Fin 4) (u v : Cell) (t : ℝ) : ℝ :=
  if vWaveInSec0 n (vWaveRot n s v) ∧ (vWaveRot n s v).2 = (vWaveRot n s u).2 + 1 ∧
      ((vWaveRot n s v).1 - (vWaveRot n s u).1 = -1 ∨
       (vWaveRot n s v).1 - (vWaveRot n s u).1 = 0 ∨
       (vWaveRot n s v).1 - (vWaveRot n s u).1 = 1) then
    vWaveLocalRate ((vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ))
      ((vWaveRot n s u).2 + 1) ((vWaveRot n s v).1 - (vWaveRot n s u).1) t
  else 0

/-- Combined four-sector death time (`0` outside the four triangular sectors). -/
noncomputable def vWaveSecTime (n : ℕ) (c : Cell) : ℝ :=
  ∑ s : Fin 4,
    if vWaveInSec0 n (vWaveRot n s c) then
      vWaveShiftedTime ((vWaveRot n s c).1 - ((n / 2 : ℕ) : ℤ)) ((vWaveRot n s c).2 + 1)
    else 0

private lemma vWaveSecTime_nonneg (n : ℕ) (c : Cell) : 0 ≤ vWaveSecTime n c := by
  unfold vWaveSecTime
  refine Finset.sum_nonneg (fun s _ => ?_)
  split_ifs with hs
  · exact vWaveShiftedTime_nonneg (by have := hs.1; omega)
  · exact le_rfl

private lemma vWaveSecTime_eq_of_mem {n : ℕ} {s₀ : Fin 4} {c : Cell}
    (hs₀ : vWaveInSec0 n (vWaveRot n s₀ c)) :
    vWaveSecTime n c =
      vWaveShiftedTime ((vWaveRot n s₀ c).1 - ((n / 2 : ℕ) : ℤ)) ((vWaveRot n s₀ c).2 + 1) := by
  unfold vWaveSecTime
  rw [Finset.sum_eq_single s₀]
  · exact if_pos hs₀
  · intro s _ hs
    exact if_neg (fun h => hs (vWaveWorker_disjoint (Or.inl h) (Or.inl hs₀)))
  · intro h; exact absurd (Finset.mem_univ s₀) h

private lemma vWaveSecTime_eq_zero_of_none {n : ℕ} {c : Cell}
    (hnone : ∀ s : Fin 4, ¬ vWaveInSec0 n (vWaveRot n s c)) :
    vWaveSecTime n c = 0 := by
  unfold vWaveSecTime
  exact Finset.sum_eq_zero (fun s _ => if_neg (hnone s))

private lemma vWaveSecRate_nonneg (n : ℕ) (s : Fin 4) (u v : Cell) (t : ℝ) :
    0 ≤ vWaveSecRate n s u v t := by
  unfold vWaveSecRate
  split_ifs
  · exact vWaveIocRate_nonneg _ _ _
  · exact le_rfl

private lemma vWaveSecRate_eq_zero_of_not_adj {n : ℕ} {s : Fin 4} {u v : Cell} {t : ℝ}
    (hadj : ¬ mooreAdj u v) : vWaveSecRate n s u v t = 0 := by
  unfold vWaveSecRate
  refine if_neg ?_
  rintro ⟨_, hy, hx⟩
  apply hadj
  rw [← vWaveRot_mooreAdj n s]
  refine ⟨?_, ?_⟩
  · intro heq; have := congrArg Prod.snd heq; omega
  · simp only [max_le_iff, abs_le]; omega

private lemma vWaveSecRate_eq_zero_before_empty {n : ℕ} {s : Fin 4} {u v : Cell} {t : ℝ}
    (ht : t < vWaveSecTime n u) : vWaveSecRate n s u v t = 0 := by
  unfold vWaveSecRate
  split_ifs with h
  · rcases h with ⟨hv, hy, hx⟩
    unfold vWaveLocalRate
    apply vWaveIocRate_eq_zero_of_le
    have hpar := vWaveParent_in_worker0 hv hy hx
    have hge := (vWaveLocal_start_ge_and_cap
      (dx := (vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ))
      (y := (vWaveRot n s u).2 + 1)
      (by rcases hpar with ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega)).1
      ((vWaveRot n s v).1 - (vWaveRot n s u).1) hx
    rcases hpar with ⟨hu, hext⟩ | ⟨hu, hsec⟩
    · have htu0 : vWaveSecTime n u = 0 := vWaveSecTime_eq_zero_of_none (fun s' hs' =>
        vWaveInExt0_not_mem_squareGrid hext (vWaveInSec0_mem_squareGrid hs'))
      have hy0 : (vWaveRot n s u).2 + 1 = 0 := by omega
      rw [if_pos hy0] at hge
      linarith
    · have htu : vWaveSecTime n u =
          vWaveShiftedTime ((vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ)) ((vWaveRot n s u).2 + 1) :=
        vWaveSecTime_eq_of_mem hsec
      have hyne : (vWaveRot n s u).2 + 1 ≠ 0 := by omega
      rw [if_neg hyne] at hge
      linarith
  · rfl

private lemma vWaveSecRate_eq_zero_after_death {n : ℕ} {s : Fin 4} {u v : Cell} {t : ℝ}
    (ht : vWaveSecTime n v < t) : vWaveSecRate n s u v t = 0 := by
  unfold vWaveSecRate
  split_ifs with h
  · rcases h with ⟨hv, hy, _⟩
    unfold vWaveLocalRate
    apply vWaveIocRate_eq_zero_of_gt
    have htv := vWaveSecTime_eq_of_mem hv
    have ex : ((vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ)) +
        ((vWaveRot n s v).1 - (vWaveRot n s u).1) = (vWaveRot n s v).1 - ((n / 2 : ℕ) : ℤ) := by
      omega
    have ey : ((vWaveRot n s u).2 + 1) + 1 = (vWaveRot n s v).2 + 1 := by omega
    rw [ex, ey, ← htv]
    exact ht
  · rfl

private lemma vWaveSecRate_integrable (n : ℕ) (s : Fin 4) (u v : Cell) :
    IntervalIntegrable (vWaveSecRate n s u v) MeasureTheory.volume 0 (vWaveSecTime n v) := by
  by_cases h : vWaveInSec0 n (vWaveRot n s v) ∧ (vWaveRot n s v).2 = (vWaveRot n s u).2 + 1 ∧
      ((vWaveRot n s v).1 - (vWaveRot n s u).1 = -1 ∨
       (vWaveRot n s v).1 - (vWaveRot n s u).1 = 0 ∨
       (vWaveRot n s v).1 - (vWaveRot n s u).1 = 1)
  · have hfn : vWaveSecRate n s u v =
        vWaveLocalRate ((vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ))
          ((vWaveRot n s u).2 + 1) ((vWaveRot n s v).1 - (vWaveRot n s u).1) := by
      funext t; unfold vWaveSecRate; exact if_pos h
    rw [hfn]
    rcases h with ⟨hv, hy, hx⟩
    have hpar := vWaveParent_in_worker0 hv hy hx
    have hy0 : 0 ≤ (vWaveRot n s u).2 + 1 := by
      rcases hpar with ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega
    have hge := (vWaveLocal_start_ge_and_cap
      (dx := (vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ))
      (y := (vWaveRot n s u).2 + 1) hy0).1
      ((vWaveRot n s v).1 - (vWaveRot n s u).1) hx
    have hbase : 0 ≤ (if (vWaveRot n s u).2 + 1 = 0 then (0 : ℝ) else
        vWaveShiftedTime ((vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ)) ((vWaveRot n s u).2 + 1)) := by
      split_ifs with hz
      · exact le_rfl
      · exact vWaveShiftedTime_nonneg (by omega)
    have ha0 : 0 ≤ vWaveShiftedTime
          (((vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ)) +
            ((vWaveRot n s v).1 - (vWaveRot n s u).1))
          (((vWaveRot n s u).2 + 1) + 1) -
        vWaveWorkLocal ((vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ))
          ((vWaveRot n s u).2 + 1) ((vWaveRot n s v).1 - (vWaveRot n s u).1) :=
      le_trans hbase hge
    have hw_nn := vWaveWorkLocal_nonneg ((vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ))
      ((vWaveRot n s u).2 + 1) ((vWaveRot n s v).1 - (vWaveRot n s u).1)
    have hend : vWaveShiftedTime
        (((vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ)) +
          ((vWaveRot n s v).1 - (vWaveRot n s u).1))
        (((vWaveRot n s u).2 + 1) + 1) = vWaveSecTime n v := by
      have ex : ((vWaveRot n s u).1 - ((n / 2 : ℕ) : ℤ)) +
          ((vWaveRot n s v).1 - (vWaveRot n s u).1) = (vWaveRot n s v).1 - ((n / 2 : ℕ) : ℤ) := by
        omega
      have ey : ((vWaveRot n s u).2 + 1) + 1 = (vWaveRot n s v).2 + 1 := by omega
      rw [ex, ey, vWaveSecTime_eq_of_mem hv]
    unfold vWaveLocalRate
    exact vWaveIocRate_intervalIntegrable ha0 (by linarith) (le_of_eq hend)
  · have hfn : vWaveSecRate n s u v = fun _ => 0 := by
      funext t; unfold vWaveSecRate; exact if_neg h
    rw [hfn]
    exact intervalIntegrable_const

private lemma sum_eq_three_cells {s : Finset Cell} {a b c : Cell} {f : Cell → ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hzero : ∀ x ∈ s, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    ∑ x ∈ s, f x = f a + f b + f c := by
  have hsub : ({a, b, c} : Finset Cell) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h1 : a ∉ ({b, c} : Finset Cell) := by simp [hab, hac]
  have h2 : b ∉ ({c} : Finset Cell) := by simp [hbc]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    ring
  · intro x hx hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hzero x hx hnot.1 hnot.2.1 hnot.2.2

private lemma sum_eq_four_cells {s : Finset Cell} {a b c d : Cell} {f : Cell → ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hzero : ∀ x ∈ s, x ≠ a → x ≠ b → x ≠ c → x ≠ d → f x = 0) :
    ∑ x ∈ s, f x = f a + f b + f c + f d := by
  have hsub : ({a, b, c, d} : Finset Cell) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h1 : a ∉ ({b, c, d} : Finset Cell) := by simp [hab, hac, had]
  have h2 : b ∉ ({c, d} : Finset Cell) := by simp [hbc, hbd]
  have h3 : c ∉ ({d} : Finset Cell) := by simp [hcd]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    ring
  · intro x hx hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hzero x hx hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2

private lemma vWaveSecRate_worker_capacity (n : ℕ) (u : Cell) (t : ℝ) :
    ∑ v ∈ mooreNeighbors u, ∑ s : Fin 4, vWaveSecRate n s u v t ≤ 1 := by
  rw [Finset.sum_comm]
  by_cases hex : ∃ s₀ : Fin 4,
      vWaveInSec0 n (vWaveRot n s₀ u) ∨ vWaveInExt0 n (vWaveRot n s₀ u)
  · rcases hex with ⟨s₀, hs₀⟩
    rw [Finset.sum_eq_single s₀]
    · let u' := vWaveRot n s₀ u
      let v₁ := vWaveRotInv n s₀ (u'.1 - 1, u'.2 + 1)
      let v₂ := vWaveRotInv n s₀ (u'.1, u'.2 + 1)
      let v₃ := vWaveRotInv n s₀ (u'.1 + 1, u'.2 + 1)
      have hv_mem : ∀ dx : ℤ, dx = -1 ∨ dx = 0 ∨ dx = 1 →
          vWaveRotInv n s₀ (u'.1 + dx, u'.2 + 1) ∈ mooreNeighbors u := by
        intro dx hdx
        rw [mem_mooreNeighbors_iff, ← vWaveRot_mooreAdj n s₀, vWaveRot_rotInv]
        refine ⟨fun heq => by have := congrArg Prod.snd heq; dsimp [u'] at this; omega, ?_⟩
        simp only [max_le_iff, abs_le]; dsimp [u']; omega
      have hv₁ : v₁ ∈ mooreNeighbors u := by
        simpa [v₁, sub_eq_add_neg] using hv_mem (-1) (Or.inl rfl)
      have hv₂ : v₂ ∈ mooreNeighbors u := by
        simpa [v₂, add_zero] using hv_mem 0 (Or.inr (Or.inl rfl))
      have hv₃ : v₃ ∈ mooreNeighbors u := hv_mem 1 (Or.inr (Or.inr rfl))
      have h12 : v₁ ≠ v₂ := fun h => by
        have := congrArg Prod.fst (vWaveRotInv_inj n s₀ h); dsimp at this; omega
      have h13 : v₁ ≠ v₃ := fun h => by
        have := congrArg Prod.fst (vWaveRotInv_inj n s₀ h); dsimp at this; omega
      have h23 : v₂ ≠ v₃ := fun h => by
        have := congrArg Prod.fst (vWaveRotInv_inj n s₀ h); dsimp at this; omega
      rw [sum_eq_three_cells hv₁ hv₂ hv₃ h12 h13 h23]
      · have hle : ∀ (dx : ℤ),
            vWaveSecRate n s₀ u (vWaveRotInv n s₀ (u'.1 + dx, u'.2 + 1)) t ≤
              vWaveLocalRate (u'.1 - ((n / 2 : ℕ) : ℤ)) (u'.2 + 1) dx t := by
          intro dx
          unfold vWaveSecRate
          rw [vWaveRot_rotInv]
          split_ifs
          · have ex : (u'.1 + dx) - u'.1 = dx := by omega
            dsimp only [u'] at ex ⊢
            rw [ex]
          · exact vWaveIocRate_nonneg _ _ _
        have r1 : vWaveSecRate n s₀ u v₁ t ≤
            vWaveLocalRate (u'.1 - ((n / 2 : ℕ) : ℤ)) (u'.2 + 1) (-1) t := by
          simpa [v₁, sub_eq_add_neg] using hle (-1)
        have r2 : vWaveSecRate n s₀ u v₂ t ≤
            vWaveLocalRate (u'.1 - ((n / 2 : ℕ) : ℤ)) (u'.2 + 1) 0 t := by
          simpa [v₂, add_zero] using hle 0
        have r3 : vWaveSecRate n s₀ u v₃ t ≤
            vWaveLocalRate (u'.1 - ((n / 2 : ℕ) : ℤ)) (u'.2 + 1) 1 t := hle 1
        have hyu : 0 ≤ u'.2 + 1 := by
          rcases hs₀ with hsec | hext
          · exact add_nonneg hsec.1 (by norm_num)
          · rcases hext with ⟨hy, _, _⟩
            rw [hy]
            norm_num
        have hcap := (vWaveLocal_start_ge_and_cap
          (dx := u'.1 - ((n / 2 : ℕ) : ℤ)) (y := u'.2 + 1) hyu).2 t
        linarith
      · intro v _ hne1 hne2 hne3
        unfold vWaveSecRate
        refine if_neg ?_
        rintro ⟨_, hy, hx⟩
        rcases hx with hx | hx | hx
        · apply hne1
          rw [← vWaveRotInv_rot n s₀ v]
          congr 1; ext <;> dsimp [u'] <;> omega
        · apply hne2
          rw [← vWaveRotInv_rot n s₀ v]
          congr 1; ext <;> dsimp [u'] <;> omega
        · apply hne3
          rw [← vWaveRotInv_rot n s₀ v]
          congr 1; ext <;> dsimp [u'] <;> omega
    · intro s _ hs
      refine Finset.sum_eq_zero (fun v _ => ?_)
      unfold vWaveSecRate
      refine if_neg ?_
      rintro ⟨hv, hy, hx⟩
      have hpar := vWaveParent_in_worker0 hv hy hx
      have hs' : vWaveInSec0 n (vWaveRot n s u) ∨ vWaveInExt0 n (vWaveRot n s u) := by
        rcases hpar with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inr h
        · exact Or.inl h
      exact hs (vWaveWorker_disjoint hs' hs₀)
    · intro h; exact absurd (Finset.mem_univ s₀) h
  · have hzero : ∀ s ∈ (Finset.univ : Finset (Fin 4)),
        ∑ v ∈ mooreNeighbors u, vWaveSecRate n s u v t = 0 := by
      intro s _
      refine Finset.sum_eq_zero (fun v _ => ?_)
      unfold vWaveSecRate
      refine if_neg ?_
      rintro ⟨hv, hy, hx⟩
      apply hex
      rcases vWaveParent_in_worker0 hv hy hx with ⟨_, h⟩ | ⟨_, h⟩
      · exact ⟨s, Or.inr h⟩
      · exact ⟨s, Or.inl h⟩
    rw [Finset.sum_eq_zero hzero]
    norm_num

private lemma vWaveSecRate_tree_completed {n : ℕ} {s₀ : Fin 4} {v : Cell}
    (hs₀ : vWaveInSec0 n (vWaveRot n s₀ v)) :
    ∫ t in (0 : ℝ)..(vWaveSecTime n v),
      (∑ u ∈ mooreNeighbors v, ∑ s : Fin 4, vWaveSecRate n s u v t) = 1 := by
  have hcol : ∀ u t, (∑ s : Fin 4, vWaveSecRate n s u v t) = vWaveSecRate n s₀ u v t := by
    intro u t
    rw [Finset.sum_eq_single s₀]
    · intro s _ hs
      unfold vWaveSecRate
      refine if_neg ?_
      rintro ⟨hv, _, _⟩
      exact hs (vWaveWorker_disjoint (Or.inl hv) (Or.inl hs₀))
    · intro h; exact absurd (Finset.mem_univ s₀) h
  have hfn : (fun t => ∑ u ∈ mooreNeighbors v, ∑ s : Fin 4, vWaveSecRate n s u v t) =
      (fun t => ∑ u ∈ mooreNeighbors v, vWaveSecRate n s₀ u v t) := by
    funext t
    exact Finset.sum_congr rfl (fun u _ => hcol u t)
  rw [hfn, intervalIntegral.integral_finsetSum (fun u _ => vWaveSecRate_integrable n s₀ u v)]
  let v' := vWaveRot n s₀ v
  let u₁ := vWaveRotInv n s₀ (v'.1 - 1, v'.2 - 1)
  let u₂ := vWaveRotInv n s₀ (v'.1, v'.2 - 1)
  let u₃ := vWaveRotInv n s₀ (v'.1 + 1, v'.2 - 1)
  have hu_mem : ∀ step : ℤ, step = -1 ∨ step = 0 ∨ step = 1 →
      vWaveRotInv n s₀ (v'.1 - step, v'.2 - 1) ∈ mooreNeighbors v := by
    intro step hstep
    rw [mem_mooreNeighbors_iff, ← vWaveRot_mooreAdj n s₀, vWaveRot_rotInv]
    refine ⟨fun heq => by have := congrArg Prod.snd heq; dsimp [v'] at this; omega, ?_⟩
    simp only [max_le_iff, abs_le]; dsimp [v']; omega
  have hu₁ : u₁ ∈ mooreNeighbors v := hu_mem 1 (Or.inr (Or.inr rfl))
  have hu₂ : u₂ ∈ mooreNeighbors v := by
    simpa [u₂, sub_zero] using hu_mem 0 (Or.inr (Or.inl rfl))
  have hu₃ : u₃ ∈ mooreNeighbors v := by
    simpa [u₃, sub_neg_eq_add] using hu_mem (-1) (Or.inl rfl)
  have h12 : u₁ ≠ u₂ := fun h => by
    have := congrArg Prod.fst (vWaveRotInv_inj n s₀ h); dsimp at this; omega
  have h13 : u₁ ≠ u₃ := fun h => by
    have := congrArg Prod.fst (vWaveRotInv_inj n s₀ h); dsimp at this; omega
  have h23 : u₂ ≠ u₃ := fun h => by
    have := congrArg Prod.fst (vWaveRotInv_inj n s₀ h); dsimp at this; omega
  rw [sum_eq_three_cells hu₁ hu₂ hu₃ h12 h13 h23]
  · have heval : ∀ step : ℤ, step = -1 ∨ step = 0 ∨ step = 1 →
        ∫ t in (0 : ℝ)..(vWaveSecTime n v),
          vWaveSecRate n s₀ (vWaveRotInv n s₀ (v'.1 - step, v'.2 - 1)) v t =
        vWaveWorkLocal ((v'.1 - ((n / 2 : ℕ) : ℤ)) - step) v'.2 step := by
      intro step hstep
      have hrate : (fun t => vWaveSecRate n s₀ (vWaveRotInv n s₀ (v'.1 - step, v'.2 - 1)) v t) =
          vWaveLocalRate ((v'.1 - ((n / 2 : ℕ) : ℤ)) - step) v'.2 step := by
        funext t
        unfold vWaveSecRate
        rw [vWaveRot_rotInv]
        have hcond : vWaveInSec0 n v' ∧ v'.2 = (v'.2 - 1) + 1 ∧
            (v'.1 - (v'.1 - step) = -1 ∨ v'.1 - (v'.1 - step) = 0 ∨
             v'.1 - (v'.1 - step) = 1) :=
          ⟨hs₀, by omega, by rcases hstep with rfl | rfl | rfl <;> omega⟩
        rw [if_pos hcond]
        dsimp only [v']
        have e1 : (vWaveRot n s₀ v).1 - step - ((n / 2 : ℕ) : ℤ) =
            (vWaveRot n s₀ v).1 - ((n / 2 : ℕ) : ℤ) - step := by omega
        have e2 : (vWaveRot n s₀ v).2 - 1 + 1 = (vWaveRot n s₀ v).2 := by omega
        have e3 : (vWaveRot n s₀ v).1 - ((vWaveRot n s₀ v).1 - step) = step := by omega
        rw [e1, e2, e3]
      rw [hrate]
      unfold vWaveLocalRate
      have hge := (vWaveLocal_start_ge_and_cap
        (dx := (v'.1 - ((n / 2 : ℕ) : ℤ)) - step) (y := v'.2) hs₀.1).1 step hstep
      have hbase : 0 ≤ (if v'.2 = 0 then (0 : ℝ) else
          vWaveShiftedTime ((v'.1 - ((n / 2 : ℕ) : ℤ)) - step) v'.2) := by
        split_ifs with hz
        · exact le_rfl
        · have hy : 0 ≤ v'.2 := hs₀.1
          have hy' : 1 ≤ v'.2 := by omega
          exact vWaveShiftedTime_nonneg hy'
      have ha0 : 0 ≤ vWaveShiftedTime (((v'.1 - ((n / 2 : ℕ) : ℤ)) - step) + step) (v'.2 + 1) -
          vWaveWorkLocal ((v'.1 - ((n / 2 : ℕ) : ℤ)) - step) v'.2 step :=
        le_trans hbase hge
      have hw_nn := vWaveWorkLocal_nonneg ((v'.1 - ((n / 2 : ℕ) : ℤ)) - step) v'.2 step
      have hend : vWaveShiftedTime (((v'.1 - ((n / 2 : ℕ) : ℤ)) - step) + step) (v'.2 + 1) =
          vWaveSecTime n v := by
        have ex : ((v'.1 - ((n / 2 : ℕ) : ℤ)) - step) + step = v'.1 - ((n / 2 : ℕ) : ℤ) := by omega
        rw [ex, vWaveSecTime_eq_of_mem hs₀]
      rw [vWaveIocRate_integral ha0 (by linarith) (le_of_eq hend)]
      ring
    have i1 : ∫ t in (0 : ℝ)..(vWaveSecTime n v), vWaveSecRate n s₀ u₁ v t =
        vWaveWorkLocal ((v'.1 - ((n / 2 : ℕ) : ℤ)) - 1) v'.2 1 :=
      heval 1 (Or.inr (Or.inr rfl))
    have i2 : ∫ t in (0 : ℝ)..(vWaveSecTime n v), vWaveSecRate n s₀ u₂ v t =
        vWaveWorkLocal (v'.1 - ((n / 2 : ℕ) : ℤ)) v'.2 0 := by
      simpa [u₂, sub_zero] using heval 0 (Or.inr (Or.inl rfl))
    have i3 : ∫ t in (0 : ℝ)..(vWaveSecTime n v), vWaveSecRate n s₀ u₃ v t =
        vWaveWorkLocal ((v'.1 - ((n / 2 : ℕ) : ℤ)) + 1) v'.2 (-1) := by
      simpa [u₃, sub_neg_eq_add] using heval (-1) (Or.inl rfl)
    rw [i1, i2, i3]
    exact vWaveWorkLocal_tree_sum (v'.1 - ((n / 2 : ℕ) : ℤ)) v'.2
  · intro u _ hne1 hne2 hne3
    have h0 : (fun t => vWaveSecRate n s₀ u v t) = fun _ => 0 := by
      funext t
      unfold vWaveSecRate
      refine if_neg ?_
      rintro ⟨_, hy, hx⟩
      rcases hx with hx | hx | hx
      · apply hne3
        rw [← vWaveRotInv_rot n s₀ u]
        congr 1; ext <;> dsimp [v'] <;> omega
      · apply hne2
        rw [← vWaveRotInv_rot n s₀ u]
        congr 1; ext <;> dsimp [v'] <;> omega
      · apply hne1
        rw [← vWaveRotInv_rot n s₀ u]
        congr 1; ext <;> dsimp [v'] <;> omega
    rw [h0, intervalIntegral.integral_zero]

private lemma vWaveShiftedTime_le_even {n k : ℕ} (hk : n = k + k) {c' : Cell}
    (hc' : vWaveInSec0 n c') :
    vWaveShiftedTime (c'.1 - ((n / 2 : ℕ) : ℤ)) (c'.2 + 1) ≤ (7 : ℝ) / 22 * n - 10 / 33 := by
  rcases c' with ⟨x, y⟩
  rcases hc' with ⟨hy0, hyx, hxy⟩
  have hm : n / 2 = k := by omega
  rw [hm]
  have hnR : (n : ℝ) = 2 * (k : ℝ) := by
    have : n = 2 * k := by omega
    exact_mod_cast this
  unfold vWaveShiftedTime vWaveTime tauY tauX wingShift
  split_ifs with hdx
  · have h1 : ((x - (k : ℤ) : ℤ) : ℝ) ≤ (((k : ℤ) - (y + 1) : ℤ) : ℝ) :=
      Int.cast_le.mpr (by omega)
    have h2 : ((y + 1 : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    push_cast at h1 h2 ⊢
    linarith
  · have h1 : (((k : ℤ) - x : ℤ) : ℝ) ≤ (((k : ℤ) - (y + 1) : ℤ) : ℝ) :=
      Int.cast_le.mpr (by omega)
    have h2 : ((y + 1 : ℤ) : ℝ) ≤ (((k : ℤ) - 1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    push_cast at h1 h2 ⊢
    linarith

private lemma vWaveShiftedTime_le_odd {n k : ℕ} (hk : n = 2 * k + 1) {c' : Cell}
    (hc' : vWaveInSec0 n c') :
    vWaveShiftedTime (c'.1 - ((n / 2 : ℕ) : ℤ)) (c'.2 + 1) ≤ (7 : ℝ) / 22 * n - 17 / 66 := by
  rcases c' with ⟨x, y⟩
  rcases hc' with ⟨hy0, hyx, hxy⟩
  have hm : n / 2 = k := by omega
  rw [hm]
  have hnR : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
  unfold vWaveShiftedTime vWaveTime tauY tauX wingShift
  split_ifs with hdx
  · have h1 : ((x - (k : ℤ) : ℤ) : ℝ) ≤ (((k : ℤ) + 1 - (y + 1) : ℤ) : ℝ) :=
      Int.cast_le.mpr (by omega)
    have h2 : ((y + 1 : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    push_cast at h1 h2 ⊢
    linarith
  · have h1 : (((k : ℤ) - x : ℤ) : ℝ) ≤ (((k : ℤ) - (y + 1) : ℤ) : ℝ) :=
      Int.cast_le.mpr (by omega)
    have h2 : ((y + 1 : ℤ) : ℝ) ≤ (((k : ℤ) - 1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    push_cast at h1 h2 ⊢
    linarith

/-- Explicit finite-`n` four-sided V-wave schedule existence for even `n ≥ 6`. -/
theorem fourSidedVWave_even_exists (n : ℕ) (hn : 6 ≤ n) (heven : Even n) :
    ∃ sched : ValidSchedule (squareGrid n), makespan sched ≤ (7 : ℝ) / 22 * n - 10 / 33 := by
  let sched : ValidSchedule (squareGrid n) :=
    { deathTime := vWaveSecTime n
      rate := fun u v t => ∑ s : Fin 4, vWaveSecRate n s u v t
      deathTime_nonneg := vWaveSecTime_nonneg n
      deathTime_ext := fun c hc =>
        vWaveSecTime_eq_zero_of_none (fun s hs => hc (vWaveInSec0_mem_squareGrid hs))
      rate_nonneg := fun u v t =>
        Finset.sum_nonneg (fun s _ => vWaveSecRate_nonneg n s u v t)
      rate_adj := fun u v t hadj =>
        Finset.sum_eq_zero (fun s _ => vWaveSecRate_eq_zero_of_not_adj hadj)
      rate_before_empty := fun u v t ht =>
        Finset.sum_eq_zero (fun s _ => vWaveSecRate_eq_zero_before_empty ht)
      rate_after_death := fun u v t ht =>
        Finset.sum_eq_zero (fun s _ => vWaveSecRate_eq_zero_after_death ht)
      worker_capacity := vWaveSecRate_worker_capacity n
      rate_integrable := fun u v => by
        have hfun : (fun t => ∑ s : Fin 4, vWaveSecRate n s u v t) =
            ∑ s : Fin 4, vWaveSecRate n s u v := by
          funext t; rw [Finset.sum_apply]
        rw [hfun]
        exact IntervalIntegrable.sum _ (fun s _ => vWaveSecRate_integrable n s u v)
      tree_completed := fun v hv => by
        obtain ⟨s₀, hs₀⟩ := vWaveSec_partition_even heven hv
        exact vWaveSecRate_tree_completed hs₀ }
  refine ⟨sched, ?_⟩
  have hne : (squareGrid n).Nonempty := ⟨(0, 0), by rw [squareGrid, mem_rectGrid]; omega⟩
  unfold makespan
  rw [dif_pos hne, Finset.sup'_le_iff]
  intro v hv
  obtain ⟨k, hk⟩ := heven
  obtain ⟨s₀, hs₀⟩ := vWaveSec_partition_even ⟨k, hk⟩ hv
  show vWaveSecTime n v ≤ (7 : ℝ) / 22 * n - 10 / 33
  rw [vWaveSecTime_eq_of_mem hs₀]
  exact vWaveShiftedTime_le_even hk hs₀

set_option maxHeartbeats 1000000
/-- Explicit finite-`n` four-sided V-wave schedule existence for odd `n ≥ 3`. -/
theorem fourSidedVWave_odd_exists (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ sched : ValidSchedule (squareGrid n), makespan sched ≤ (7 : ℝ) / 22 * n - 17 / 66 := by
  obtain ⟨k, hk⟩ := hodd
  have hk_pos : 1 ≤ k := by omega
  have hm : n / 2 = k := by omega
  let ctr : Cell := ((k : ℤ), (k : ℤ))
  let a₀ : Cell := ((k : ℤ), (k : ℤ) - 1)
  let a₁ : Cell := ((k : ℤ) - 1, (k : ℤ))
  let a₂ : Cell := ((k : ℤ), (k : ℤ) + 1)
  let a₃ : Cell := ((k : ℤ) + 1, (k : ℤ))
  let isApex : Cell → Prop := fun u => u = a₀ ∨ u = a₁ ∨ u = a₂ ∨ u = a₃
  haveI : DecidablePred isApex := fun u =>
    inferInstanceAs (Decidable (u = a₀ ∨ u = a₁ ∨ u = a₂ ∨ u = a₃))
  let tApex : ℝ := vWaveShiftedTime 0 (k : ℤ)
  let tCtr : ℝ := tApex + 1 / 4
  have htApex_nn : 0 ≤ tApex := vWaveShiftedTime_nonneg (by omega)
  have htCtr_nn : 0 ≤ tCtr := by dsimp [tCtr]; linarith
  have hctr_mem : ctr ∈ squareGrid n := by rw [squareGrid, mem_rectGrid]; dsimp [ctr]; omega
  have hctr_none : ∀ s : Fin 4,
      ¬ (vWaveInSec0 n (vWaveRot n s ctr) ∨ vWaveInExt0 n (vWaveRot n s ctr)) := by
    intro s
    fin_cases s <;> simp only [vWaveInSec0, vWaveInExt0, vWaveRot, ctr] <;> omega
  have ha_rot : vWaveRot n 0 a₀ = a₀ ∧ vWaveRot n 1 a₁ = a₀ ∧
      vWaveRot n 2 a₂ = a₀ ∧ vWaveRot n 3 a₃ = a₀ := by
    constructor
    · rfl
    constructor
    · apply Prod.ext
      · dsimp [vWaveRot, a₀, a₁]
        omega
      · rfl
    constructor
    · apply Prod.ext
      · dsimp [vWaveRot, a₀, a₂]
        omega
      · dsimp [vWaveRot, a₀, a₂]
        omega
    · apply Prod.ext
      · rfl
      · dsimp [vWaveRot, a₀, a₃]
        omega
  have ha₀_sec : vWaveInSec0 n a₀ := by
    simp only [vWaveInSec0, a₀]; omega
  have hapex_sec : ∀ u, isApex u → ∃ s : Fin 4, vWaveRot n s u = a₀ := by
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨0, ha_rot.1⟩
    · exact ⟨1, ha_rot.2.1⟩
    · exact ⟨2, ha_rot.2.2.1⟩
    · exact ⟨3, ha_rot.2.2.2⟩
  have hapex_ne_ctr : ∀ u, isApex u → u ≠ ctr := by
    intro u hu heq
    rcases hu with rfl | rfl | rfl | rfl <;>
      simp only [a₀, a₁, a₂, a₃, ctr, Prod.mk.injEq] at heq <;> omega
  have hapex_time : ∀ u, isApex u → vWaveSecTime n u = tApex := by
    intro u hu
    obtain ⟨s, hs⟩ := hapex_sec u hu
    have hsec : vWaveInSec0 n (vWaveRot n s u) := hs ▸ ha₀_sec
    rw [vWaveSecTime_eq_of_mem hsec, hs, hm]
    dsimp only [a₀, tApex]
    have e1 : (k : ℤ) - (k : ℤ) = 0 := by omega
    have e2 : (k : ℤ) - 1 + 1 = (k : ℤ) := by omega
    rw [e1, e2]
  have hapex_secRate_zero : ∀ u, isApex u → ∀ s v t, vWaveSecRate n s u v t = 0 := by
    intro u hu s v t
    obtain ⟨s₀, hs₀⟩ := hapex_sec u hu
    unfold vWaveSecRate
    refine if_neg ?_
    rintro ⟨hv, hy, hx⟩
    have hpar := vWaveParent_in_worker0 hv hy hx
    have hsu : vWaveInSec0 n (vWaveRot n s u) ∨ vWaveInExt0 n (vWaveRot n s u) := by
      rcases hpar with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr h
      · exact Or.inl h
    have heqs : s = s₀ := vWaveWorker_disjoint hsu (Or.inl (hs₀ ▸ ha₀_sec))
    subst heqs
    rw [hs₀] at hy
    rcases hv with ⟨_, hlt, hsum⟩
    dsimp [a₀] at hy
    omega
  have hapex_adj : ∀ u, isApex u → mooreAdj u ctr := by
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl <;>
      refine ⟨fun heq => by simp only [a₀, a₁, a₂, a₃, ctr, Prod.mk.injEq] at heq; omega,
        by simp only [a₀, a₁, a₂, a₃, ctr, max_le_iff, abs_le]; omega⟩
  let sched : ValidSchedule (squareGrid n) :=
    { deathTime := fun c => if c = ctr then tCtr else vWaveSecTime n c
      rate := fun u v t =>
        if v = ctr ∧ isApex u then vWaveIocRate tApex tCtr t
        else ∑ s : Fin 4, vWaveSecRate n s u v t
      deathTime_nonneg := fun c => by
        split_ifs
        · exact htCtr_nn
        · exact vWaveSecTime_nonneg n c
      deathTime_ext := fun c hc => by
        have hne : c ≠ ctr := fun heq => hc (heq ▸ hctr_mem)
        rw [if_neg hne]
        exact vWaveSecTime_eq_zero_of_none (fun s hs => hc (vWaveInSec0_mem_squareGrid hs))
      rate_nonneg := fun u v t => by
        split_ifs
        · exact vWaveIocRate_nonneg _ _ _
        · exact Finset.sum_nonneg (fun s _ => vWaveSecRate_nonneg n s u v t)
      rate_adj := fun u v t hadj => by
        split_ifs with h
        · exact absurd (h.1 ▸ hapex_adj u h.2) hadj
        · exact Finset.sum_eq_zero (fun s _ => vWaveSecRate_eq_zero_of_not_adj hadj)
      rate_before_empty := fun u v t ht => by
        split_ifs with h
        · rw [if_neg (hapex_ne_ctr u h.2), hapex_time u h.2] at ht
          exact vWaveIocRate_eq_zero_of_le tApex tCtr t ht.le
        · refine Finset.sum_eq_zero (fun s _ => ?_)
          by_cases hu : u = ctr
          · subst hu
            unfold vWaveSecRate
            refine if_neg ?_
            rintro ⟨hv, hy, hx⟩
            apply hctr_none s
            rcases vWaveParent_in_worker0 hv hy hx with ⟨_, hh⟩ | ⟨_, hh⟩
            · exact Or.inr hh
            · exact Or.inl hh
          · rw [if_neg hu] at ht
            exact vWaveSecRate_eq_zero_before_empty ht
      rate_after_death := fun u v t ht => by
        split_ifs with h
        · rw [h.1, if_pos rfl] at ht
          exact vWaveIocRate_eq_zero_of_gt tApex tCtr t ht
        · refine Finset.sum_eq_zero (fun s _ => ?_)
          by_cases hv : v = ctr
          · subst hv
            unfold vWaveSecRate
            refine if_neg ?_
            rintro ⟨hsec, _, _⟩
            exact hctr_none s (Or.inl hsec)
          · rw [if_neg hv] at ht
            exact vWaveSecRate_eq_zero_after_death ht
      worker_capacity := fun u t => by
        by_cases hu : isApex u
        · have hcmem : ctr ∈ mooreNeighbors u :=
            (mem_mooreNeighbors_iff u ctr).2 (hapex_adj u hu)
          rw [Finset.sum_eq_single_of_mem ctr hcmem]
          · rw [if_pos ⟨rfl, hu⟩]
            exact vWaveIocRate_le_one _ _ _
          · intro v _ hvc
            rw [if_neg (fun hc => hvc hc.1)]
            exact Finset.sum_eq_zero (fun s _ => hapex_secRate_zero u hu s v t)
        · have hcongr : ∑ v ∈ mooreNeighbors u,
              (if v = ctr ∧ isApex u then vWaveIocRate tApex tCtr t
               else ∑ s : Fin 4, vWaveSecRate n s u v t) =
              ∑ v ∈ mooreNeighbors u, ∑ s : Fin 4, vWaveSecRate n s u v t :=
            Finset.sum_congr rfl (fun v _ => if_neg (fun hc => hu hc.2))
          rw [hcongr]
          exact vWaveSecRate_worker_capacity n u t
      rate_integrable := fun u v => by
        by_cases hv : v = ctr
        · subst hv
          rw [if_pos rfl]
          by_cases hu : isApex u
          · have hfn : (fun t => if ctr = ctr ∧ isApex u then vWaveIocRate tApex tCtr t
                else ∑ s : Fin 4, vWaveSecRate n s u ctr t) = vWaveIocRate tApex tCtr := by
              funext t; exact if_pos ⟨rfl, hu⟩
            rw [hfn]
            exact vWaveIocRate_intervalIntegrable htApex_nn (by dsimp [tCtr]; linarith) le_rfl
          · have hfn : (fun t => if ctr = ctr ∧ isApex u then vWaveIocRate tApex tCtr t
                else ∑ s : Fin 4, vWaveSecRate n s u ctr t) = fun _ => 0 := by
              funext t
              rw [if_neg (fun hc => hu hc.2)]
              refine Finset.sum_eq_zero (fun s _ => ?_)
              unfold vWaveSecRate
              exact if_neg (fun hc => hctr_none s (Or.inl hc.1))
            rw [hfn]
            exact intervalIntegrable_const
        · rw [if_neg hv]
          have hfn : (fun t => if v = ctr ∧ isApex u then vWaveIocRate tApex tCtr t
              else ∑ s : Fin 4, vWaveSecRate n s u v t) =
              ∑ s : Fin 4, vWaveSecRate n s u v := by
            funext t
            rw [if_neg (fun hc => hv hc.1), Finset.sum_apply]
          rw [hfn]
          exact IntervalIntegrable.sum _ (fun s _ => vWaveSecRate_integrable n s u v)
      tree_completed := fun v hv => by
        by_cases hvc : v = ctr
        · subst hvc
          rw [if_pos rfl]
          have hmem : ∀ u, isApex u → u ∈ mooreNeighbors ctr := fun u hu =>
            (mem_mooreNeighbors_iff ctr u).2 (mooreAdj_symm (hapex_adj u hu))
          have hm0 := hmem a₀ (Or.inl rfl)
          have hm1 := hmem a₁ (Or.inr (Or.inl rfl))
          have hm2 := hmem a₂ (Or.inr (Or.inr (Or.inl rfl)))
          have hm3 := hmem a₃ (Or.inr (Or.inr (Or.inr rfl)))
          have d01 : a₀ ≠ a₁ := fun h => by simp only [a₀, a₁, Prod.mk.injEq] at h; omega
          have d02 : a₀ ≠ a₂ := fun h => by simp only [a₀, a₂, Prod.mk.injEq] at h; omega
          have d03 : a₀ ≠ a₃ := fun h => by simp only [a₀, a₃, Prod.mk.injEq] at h; omega
          have d12 : a₁ ≠ a₂ := fun h => by simp only [a₁, a₂, Prod.mk.injEq] at h; omega
          have d13 : a₁ ≠ a₃ := fun h => by simp only [a₁, a₃, Prod.mk.injEq] at h; omega
          have d23 : a₂ ≠ a₃ := fun h => by simp only [a₂, a₃, Prod.mk.injEq] at h; omega
          have hsum_fn : (fun t => ∑ u ∈ mooreNeighbors ctr,
              (if ctr = ctr ∧ isApex u then vWaveIocRate tApex tCtr t
               else ∑ s : Fin 4, vWaveSecRate n s u ctr t)) =
              (fun t => (4 : ℝ) * vWaveIocRate tApex tCtr t) := by
            funext t
            rw [sum_eq_four_cells hm0 hm1 hm2 hm3 d01 d02 d03 d12 d13 d23]
            · simp [isApex]
              ring
            · intro u _ h0 h1 h2 h3
              have hna : ¬ isApex u := by
                intro hu
                dsimp [isApex] at hu
                rcases hu with hu | hu | hu | hu
                · exact h0 hu
                · exact h1 hu
                · exact h2 hu
                · exact h3 hu
              rw [if_neg (fun hc => hna hc.2)]
              refine Finset.sum_eq_zero (fun s _ => ?_)
              unfold vWaveSecRate
              exact if_neg (fun hc => hctr_none s (Or.inl hc.1))
          rw [hsum_fn, intervalIntegral.integral_const_mul,
            vWaveIocRate_integral htApex_nn (by dsimp [tCtr]; linarith) le_rfl]
          dsimp [tCtr]
          norm_num
        · rw [if_neg hvc]
          have hfn : (fun t => ∑ u ∈ mooreNeighbors v,
              (if v = ctr ∧ isApex u then vWaveIocRate tApex tCtr t
               else ∑ s : Fin 4, vWaveSecRate n s u v t)) =
              (fun t => ∑ u ∈ mooreNeighbors v, ∑ s : Fin 4, vWaveSecRate n s u v t) := by
            funext t
            exact Finset.sum_congr rfl (fun u _ => if_neg (fun hc => hvc hc.1))
          rw [hfn]
          have hne_half : v ≠ (((n / 2 : ℕ) : ℤ), ((n / 2 : ℕ) : ℤ)) := by
            rw [hm]; exact hvc
          obtain ⟨s₀, hs₀⟩ := vWaveSec_partition_odd ⟨k, hk⟩ hv hne_half
          exact vWaveSecRate_tree_completed hs₀ }
  refine ⟨sched, ?_⟩
  have hne : (squareGrid n).Nonempty := ⟨ctr, hctr_mem⟩
  unfold makespan
  rw [dif_pos hne, Finset.sup'_le_iff]
  intro v hv
  show (if v = ctr then tCtr else vWaveSecTime n v) ≤ (7 : ℝ) / 22 * n - 17 / 66
  split_ifs with hvc
  · have hnR : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    dsimp only [tCtr, tApex]
    unfold vWaveShiftedTime vWaveTime tauY tauX
    rw [if_pos (le_refl (0 : ℤ))]
    push_cast
    linarith
  · have hne_half : v ≠ (((n / 2 : ℕ) : ℤ), ((n / 2 : ℕ) : ℤ)) := by
      rw [hm]; exact hvc
    obtain ⟨s₀, hs₀⟩ := vWaveSec_partition_odd ⟨k, hk⟩ hv hne_half
    rw [vWaveSecTime_eq_of_mem hs₀]
    exact vWaveShiftedTime_le_odd hk hs₀

set_option maxHeartbeats 200000

/-- Finite-`n` upper bound for even `n ≥ 6`: `T(n × n) ≤ (7/22) n - 10/33`. -/
theorem upper_bound_even (n : ℕ) (hn : 6 ≤ n) (heven : Even n) :
    T_square n ≤ (7 : ℝ) / 22 * n - 10 / 33 := by
  rcases fourSidedVWave_even_exists n hn heven with ⟨sched, hM⟩
  exact optTime_le_of_schedule sched hM

/-- Finite-`n` upper bound for odd `n ≥ 3`: `T(n × n) ≤ (7/22) n - 17/66`. -/
theorem upper_bound_odd (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    T_square n ≤ (7 : ℝ) / 22 * n - 17 / 66 := by
  rcases fourSidedVWave_odd_exists n hn hodd with ⟨sched, hM⟩
  exact optTime_le_of_schedule sched hM

/-- Unified finite-`n` upper bound for all `n ≥ 6`: `T(n × n) ≤ (7/22) n - 17/66`. -/
theorem upper_bound_ge_six (n : ℕ) (hn : 6 ≤ n) :
    T_square n ≤ (7 : ℝ) / 22 * n - 17 / 66 := by
  rcases Nat.even_or_odd n with he | ho
  · have h := upper_bound_even n hn he
    linarith
  · exact upper_bound_odd n (by omega) ho

/-- Divided finite-`n` upper bound: for `n ≥ 6`, `T(n × n) / n ≤ 7/22`. -/
theorem T_square_div_le (n : ℕ) (hn : 6 ≤ n) :
    T_square n / (n : ℝ) ≤ (7 : ℝ) / 22 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ hn_pos]
  have h := upper_bound_ge_six n hn
  linarith

/--
**Asymptotic Upper Bound**:
`limsup_{n → ∞} T(n × n) / n ≤ 7 / 22`.
-/
theorem limsup_T_square_div_le :
    Filter.limsup (fun n : ℕ => T_square n / (n : ℝ)) atTop ≤ (7 : ℝ) / 22 := by
  have hnonneg : ∀ n : ℕ, 0 ≤ T_square n / (n : ℝ) := by
    intro n
    have hT : 0 ≤ T_square n := by
      unfold T_square optTime
      apply Real.sInf_nonneg
      rintro T ⟨sched, hT⟩
      exact le_trans (makespan_nonneg sched) hT
    exact div_nonneg hT (Nat.cast_nonneg n)
  refine Filter.limsup_le_of_le ?_ ?_
  · exact Filter.isCoboundedUnder_le_of_le atTop hnonneg
  · exact Filter.eventually_atTop.2 ⟨6, fun n hn => T_square_div_le n hn⟩

end TreeCutting
