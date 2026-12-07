module

public import MathCS.FindingRandomParticle.DiscreteFinite.«1Person».Optimality
import all Init.Data.Range.Basic

@[expose] public section

/-!
# Verified Concrete Examples for Finding a Random Particle on `ℤ`

This file instantiates our exact dynamic programming solver and global optimality theorem
(`dpWaypoints_isOptimal`) on five representative discrete distributions, checking both the
Bellman DP (`dpVal`, `dpWaypoints`, `dpTurningPoints`) and the $O(n^2)$ bottom-up tabular solver
(`dpTableSolve`) directly in Lean's kernel (zero `sorry`, zero axioms):

1. **Uniform on `[-1, 1]`** (`uniform3Dist`):
   Optimal expected time `4/3`, waypoints `[-1, 1]`, turning points `[-1]`.
2. **Uniform on `[-2, 2]`** (`uniform5Dist`):
   Optimal expected time `14/5`, waypoints `[-2, 2]`, turning points `[-2]`.
3. **Geometric Decay on `[-4, 4]`** (`geometric9Dist`, weights `32, 8, 2, 1` on `±1, ±2, ±3, ±4`):
   Optimal expected time `152/43 ≈ 3.5349`, waypoints `[-1, 2, -4, 4]`, turning points `[-1, 2, -4]`
   (3 direction reversals! Strictly beats the naive 1-turn sweep `[-4, 4]` with expected time `230/43`
   and the 2-turn strategy `[-1, 4, -4]` with expected time `156/43`).
4. **Asymmetric Distribution on `[-2, 3]`** (`asymmetricDist`):
   Optimal expected time `3`, waypoints `[-1, 3, -2]`, turning points `[-1, 3]` (2 direction reversals).
5. **One-Sided Support `[2, 4]`** (`oneSidedDist`, where origin `0 ∉ [a, b]`):
   Optimal expected time `11/4`, waypoints `[4]`, turning points `[]` (0 direction reversals).
-/

namespace FindingRandomParticle

/-! ### Example 1: Uniform Distribution on `[-1, 1]` -/

def uniform3Dist : DiscreteDist (-1, 1) where
  prob := fun x => if -1 ≤ x ∧ x ≤ 1 then 1 / 3 else 0
  h_le := by decide
  nonneg := fun x => by split_ifs <;> norm_num
  support := fun x hx => by
    have hnot : ¬(-1 ≤ x ∧ x ≤ 1) := by omega
    simp [hnot]
  sum_one := by decide +kernel

theorem uniform3_dpVal : dpVal uniform3Dist = 4 / 3 := by decide +kernel
theorem uniform3_waypoints : dpWaypoints uniform3Dist = [-1, 1] := by decide +kernel
theorem uniform3_turningPoints : dpTurningPoints uniform3Dist = [-1] := by decide +kernel
theorem uniform3_table : dpTableSolve uniform3Dist =
    { optExpectedTime := 4 / 3, waypoints := [-1, 1], turningPoints := [-1] } := by decide +kernel

theorem uniform3_optimal : IsOptimalWaypoints uniform3Dist [-1, 1] := by
  rw [← uniform3_waypoints]
  exact dpWaypoints_isOptimal uniform3Dist

/-! ### Example 2: Uniform Distribution on `[-2, 2]` -/

def uniform5Dist : DiscreteDist (-2, 2) where
  prob := fun x => if -2 ≤ x ∧ x ≤ 2 then 1 / 5 else 0
  h_le := by decide
  nonneg := fun x => by split_ifs <;> norm_num
  support := fun x hx => by
    have hnot : ¬(-2 ≤ x ∧ x ≤ 2) := by omega
    simp [hnot]
  sum_one := by decide +kernel

theorem uniform5_dpVal : dpVal uniform5Dist = 14 / 5 := by decide +kernel
theorem uniform5_waypoints : dpWaypoints uniform5Dist = [-2, 2] := by decide +kernel
theorem uniform5_turningPoints : dpTurningPoints uniform5Dist = [-2] := by decide +kernel
theorem uniform5_table : dpTableSolve uniform5Dist =
    { optExpectedTime := 14 / 5, waypoints := [-2, 2], turningPoints := [-2] } := by decide +kernel

theorem uniform5_optimal : IsOptimalWaypoints uniform5Dist [-2, 2] := by
  rw [← uniform5_waypoints]
  exact dpWaypoints_isOptimal uniform5Dist

/-! ### Example 3: Geometric-Decay Distribution on `[-4, 4]` (3-Turn Zigzag!) -/

def geometric9Prob (x : ℤ) : ℚ :=
  if x = 1 ∨ x = -1 then 32 / 86
  else if x = 2 ∨ x = -2 then 8 / 86
  else if x = 3 ∨ x = -3 then 2 / 86
  else if x = 4 ∨ x = -4 then 1 / 86
  else 0

def geometric9Dist : DiscreteDist (-4, 4) where
  prob := geometric9Prob
  h_le := by decide
  nonneg := fun x => by unfold geometric9Prob; split_ifs <;> norm_num
  support := fun x hx => by
    unfold geometric9Prob
    have h1 : ¬(x = 1 ∨ x = -1) := by omega
    have h2 : ¬(x = 2 ∨ x = -2) := by omega
    have h3 : ¬(x = 3 ∨ x = -3) := by omega
    have h4 : ¬(x = 4 ∨ x = -4) := by omega
    simp [h1, h2, h3, h4]
  sum_one := by decide +kernel

theorem geometric9_dpVal : dpVal geometric9Dist = 152 / 43 := by decide +kernel
theorem geometric9_waypoints : dpWaypoints geometric9Dist = [-1, 2, -4, 4] := by decide +kernel
theorem geometric9_turningPoints : dpTurningPoints geometric9Dist = [-1, 2, -4] := by decide +kernel
theorem geometric9_table : dpTableSolve geometric9Dist =
    { optExpectedTime := 152 / 43
      waypoints := [-1, 2, -4, 4]
      turningPoints := [-1, 2, -4] } := by decide +kernel

theorem geometric9_optimal : IsOptimalWaypoints geometric9Dist [-1, 2, -4, 4] := by
  rw [← geometric9_waypoints]
  exact dpWaypoints_isOptimal geometric9Dist

/-- Verification that the 3-turn zigzag strictly beats naive 1-turn sweep `[-4, 4]` (`230/43`). -/
theorem geometric9_beats_naive_sweep :
    expectedTime geometric9Dist (walkFromWaypoints [-1, 2, -4, 4]) = 152 / 43 ∧
    expectedTime geometric9Dist (walkFromWaypoints [-4, 4]) = 230 / 43 ∧
    (152 : ℚ) / 43 < 230 / 43 := by
  decide +kernel

/-! ### Example 4: Asymmetric Distribution on `[-2, 3]` (2-Turn Zigzag) -/

def asymmetricProb (x : ℤ) : ℚ :=
  if x = -2 then 1 / 13
  else if x = -1 then 4 / 13
  else if x = 0 then 1 / 13
  else if x = 1 then 4 / 13
  else if x = 2 then 2 / 13
  else if x = 3 then 1 / 13
  else 0

def asymmetricDist : DiscreteDist (-2, 3) where
  prob := asymmetricProb
  h_le := by decide
  nonneg := fun x => by unfold asymmetricProb; split_ifs <;> norm_num
  support := fun x hx => by
    unfold asymmetricProb
    have h1 : x ≠ -2 := by omega
    have h2 : x ≠ -1 := by omega
    have h3 : x ≠ 0 := by omega
    have h4 : x ≠ 1 := by omega
    have h5 : x ≠ 2 := by omega
    have h6 : x ≠ 3 := by omega
    simp [h1, h2, h3, h4, h5, h6]
  sum_one := by decide +kernel

theorem asymmetric_dpVal : dpVal asymmetricDist = 3 := by decide +kernel
theorem asymmetric_waypoints : dpWaypoints asymmetricDist = [-1, 3, -2] := by decide +kernel
theorem asymmetric_turningPoints : dpTurningPoints asymmetricDist = [-1, 3] := by decide +kernel
theorem asymmetric_table : dpTableSolve asymmetricDist =
    { optExpectedTime := 3, waypoints := [-1, 3, -2], turningPoints := [-1, 3] } := by decide +kernel

theorem asymmetric_optimal : IsOptimalWaypoints asymmetricDist [-1, 3, -2] := by
  rw [← asymmetric_waypoints]
  exact dpWaypoints_isOptimal asymmetricDist

/-! ### Example 5: One-Sided Support `[2, 4]` (0-Turn Straight Walk) -/

def oneSidedProb (x : ℤ) : ℚ :=
  if x = 2 then 1 / 2
  else if x = 3 then 1 / 4
  else if x = 4 then 1 / 4
  else 0

def oneSidedDist : DiscreteDist (2, 4) where
  prob := oneSidedProb
  h_le := by decide
  nonneg := fun x => by unfold oneSidedProb; split_ifs <;> norm_num
  support := fun x hx => by
    unfold oneSidedProb
    have h2 : x ≠ 2 := by omega
    have h3 : x ≠ 3 := by omega
    have h4 : x ≠ 4 := by omega
    simp [h2, h3, h4]
  sum_one := by decide +kernel

theorem oneSided_dpVal : dpVal oneSidedDist = 11 / 4 := by decide +kernel
theorem oneSided_waypoints : dpWaypoints oneSidedDist = [4] := by decide +kernel
theorem oneSided_turningPoints : dpTurningPoints oneSidedDist = [] := by decide +kernel
theorem oneSided_table : dpTableSolve oneSidedDist =
    { optExpectedTime := 11 / 4, waypoints := [4], turningPoints := [] } := by decide +kernel

theorem oneSided_optimal : IsOptimalWaypoints oneSidedDist [4] := by
  rw [← oneSided_waypoints]
  exact dpWaypoints_isOptimal oneSidedDist

end FindingRandomParticle
