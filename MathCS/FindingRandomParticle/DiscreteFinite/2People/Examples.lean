module

public import MathCS.FindingRandomParticle.DiscreteFinite.«2People».WaveSearch
import all Init.Data.Range.Basic

@[expose] public section

/-!
# Verified Benchmark Examples for 2-Person Find-and-Return-to-0 Search

This file verifies our solvers and structural theorems on four concrete distributions directly in
Lean's kernel (zero `sorry`, zero axioms):

1. **Binomial Distribution on `[-5, 5]`** (`binomial11Dist`, `p(k) = C(10, k + 5) / 1024`, peak at `0`):
   * Universal wireless lower bound: `2 · E[|X|] = 315 / 128 = 2.4609375`.
   * Optimal 2-person face-to-face strategy: synchronized check-ins at `0` with rounds
     `[(-1, 1), (-2, 2), (-3, 3), (-4, 4), (-5, 5)]`, achieving **`955 / 256 = 3.73046875`**
     (verified by `syncDPTableSolve`, `symFullReturnDP`, and direct trajectory simulation
     `expectedReturnTime`).
   * Strictly beats naive no-check-in (`965 / 128 = 7.5390625`), 2-round check-in (`633 / 128`),
     and 3-round check-in (`969 / 256`).
2. **Asymmetric Distribution on `[-1, 3]`** (`asymmetric2Dist`):
   * Optimal synchronized plan `[(-1, 3)]`: Agent 1 checks `-1` and waits at `0` while Agent 2
     sweeps `1, 2, 3`, achieving `18 / 5 = 3.6`.
3. **One-Sided Support `[2, 4]`** (`oneSided2Dist`):
   * Optimal plan `[(0, 4)]` (Agent 1 stays at `0`, Agent 2 sweeps `[2, 4]`): achieves `11 / 2 = 5.5`,
     tightly matching the universal speed-of-light lower bound `2 · E[|X|] = 11 / 2`!
4. **Asynchronous Check-In Beats Synchronized Check-In** (`asyncBeatsSyncDist` on `[-3, 3]`):
   * Proves that asynchronous ray waves `([(3, 0)], [(1, 0), (2, 0), (3, 0)])` achieve
     `117 / 23 ≈ 5.0870`, strictly beating the optimal synchronized-at-`0` plan (`127 / 23 ≈ 5.5217`).
-/

namespace FindingRandomParticle.TwoPeople

/-! ### Example 1: Shifted Binomial Distribution `B(10, 1/2)` on `[-5, 5]` (Peak at `0`) -/

/-- Exact binomial probability `p(k) = C(10, k + 5) / 1024` for `k ∈ [-5, 5]`. -/
def binomial11Prob (x : ℤ) : ℚ :=
  if x = 0 then 252 / 1024
  else if x = 1 ∨ x = -1 then 210 / 1024
  else if x = 2 ∨ x = -2 then 120 / 1024
  else if x = 3 ∨ x = -3 then 45 / 1024
  else if x = 4 ∨ x = -4 then 10 / 1024
  else if x = 5 ∨ x = -5 then 1 / 1024
  else 0

def binomial11Dist : DiscreteDist (-5, 5) where
  prob := binomial11Prob
  h_le := by decide
  nonneg := fun x => by unfold binomial11Prob; split_ifs <;> norm_num
  support := fun x hx => by
    unfold binomial11Prob
    have h0 : x ≠ 0 := by omega
    have h1 : ¬(x = 1 ∨ x = -1) := by omega
    have h2 : ¬(x = 2 ∨ x = -2) := by omega
    have h3 : ¬(x = 3 ∨ x = -3) := by omega
    have h4 : ¬(x = 4 ∨ x = -4) := by omega
    have h5 : ¬(x = 5 ∨ x = -5) := by omega
    simp [h0, h1, h2, h3, h4, h5]
  sum_one := by decide +kernel

/-- Universal speed-of-light / wireless lower bound on Binomial `[-5, 5]`: `2 · E[|X|] = 315 / 128`. -/
theorem binomial11_wireless_lower_bound :
    2 * expectedAbs binomial11Dist = 315 / 128 := by
  decide +kernel

/-- Bottom-up synchronized check-in DP on Binomial `[-5, 5]`: `955 / 256` with rounds `±1, ±2, ±3, ±4, ±5`. -/
theorem binomial11_syncDP :
    syncDPTableSolve binomial11Dist =
      { optExpectedTime := 955 / 256
        rounds := [(-1, 1), (-2, 2), (-3, 3), (-4, 4), (-5, 5)] } := by
  decide +kernel

/-- Fast $O(n^2)$ symmetric DP agrees identically: `(955 / 256, [1, 2, 3, 4, 5])`. -/
theorem binomial11_symDP :
    symFullReturnDP binomial11Dist 5 = (955 / 256, [1, 2, 3, 4, 5]) := by
  decide +kernel

/-- Exact face-to-face trajectory simulation confirms `expectedReturnTime = 955 / 256`. -/
theorem binomial11_traj_exact :
    let (w₁, w₂) := roundsToTrajs [(-1, 1), (-2, 2), (-3, 3), (-4, 4), (-5, 5)]
    expectedReturnTime binomial11Dist w₁ w₂ = 955 / 256 := by
  decide +kernel

/-- Comparison against naive no-check-in (`965/128`), 2-round (`633/128`), and 3-round (`969/256`). -/
theorem binomial11_beats_baselines :
    let (n1, n2) := roundsToTrajs [(-5, 5)]
    let (r2a, r2b) := roundsToTrajs [(-1, 1), (-5, 5)]
    let (r3a, r3b) := roundsToTrajs [(-1, 1), (-3, 3), (-5, 5)]
    expectedReturnTime binomial11Dist n1 n2 = 965 / 128 ∧
    expectedReturnTime binomial11Dist r2a r2b = 633 / 128 ∧
    expectedReturnTime binomial11Dist r3a r3b = 969 / 256 ∧
    (955 : ℚ) / 256 < 969 / 256 := by
  decide +kernel

/-! ### Example 2: Asymmetric Distribution on `[-1, 3]` -/

def asymmetric2Prob (x : ℤ) : ℚ :=
  if x = -1 then 1 / 10
  else if x = 1 then 4 / 10
  else if x = 2 then 4 / 10
  else if x = 3 then 1 / 10
  else 0

def asymmetric2Dist : DiscreteDist (-1, 3) where
  prob := asymmetric2Prob
  h_le := by decide
  nonneg := fun x => by unfold asymmetric2Prob; split_ifs <;> norm_num
  support := fun x hx => by
    unfold asymmetric2Prob
    have h1 : x ≠ -1 := by omega
    have h2 : x ≠ 1 := by omega
    have h3 : x ≠ 2 := by omega
    have h4 : x ≠ 3 := by omega
    simp [h1, h2, h3, h4]
  sum_one := by decide +kernel

theorem asymmetric2_syncDP :
    syncDPTableSolve asymmetric2Dist =
      { optExpectedTime := 18 / 5, rounds := [(-1, 3)] } := by
  decide +kernel

theorem asymmetric2_traj_exact :
    let (w₁, w₂) := roundsToTrajs [(-1, 3)]
    expectedReturnTime asymmetric2Dist w₁ w₂ = 18 / 5 := by
  decide +kernel

/-! ### Example 3: One-Sided Support `[2, 4]` (Tight Speed-of-Light Global Optimum!) -/

def oneSided2Prob (x : ℤ) : ℚ :=
  if x = 2 then 1 / 2
  else if x = 3 then 1 / 4
  else if x = 4 then 1 / 4
  else 0

def oneSided2Dist : DiscreteDist (2, 4) where
  prob := oneSided2Prob
  h_le := by decide
  nonneg := fun x => by unfold oneSided2Prob; split_ifs <;> norm_num
  support := fun x hx => by
    unfold oneSided2Prob
    have h2 : x ≠ 2 := by omega
    have h3 : x ≠ 3 := by omega
    have h4 : x ≠ 4 := by omega
    simp [h2, h3, h4]
  sum_one := by decide +kernel

theorem oneSided2_syncDP :
    syncDPTableSolve oneSided2Dist =
      { optExpectedTime := 11 / 2, rounds := [(0, 4)] } := by
  decide +kernel

/-- On one-sided `[2, 4]`, `[(0, 4)]` achieves `11/2 = 2 · E[|X|]`, hence is globally optimal over
**all** possible 2-agent strategies! -/
theorem oneSided2_globally_optimal :
    let (w₁, w₂) := roundsToTrajs [(0, 4)]
    expectedReturnTime oneSided2Dist w₁ w₂ = 11 / 2 ∧
    ∀ u₁ u₂ : Traj, CoversPair (2, 4) u₁ u₂ →
      expectedReturnTime oneSided2Dist w₁ w₂ ≤ expectedReturnTime oneSided2Dist u₁ u₂ := by
  have hval :
      let (w₁, w₂) := roundsToTrajs [(0, 4)]
      expectedReturnTime oneSided2Dist w₁ w₂ = 11 / 2 := by decide +kernel
  have hlb : 2 * expectedAbs oneSided2Dist = 11 / 2 := by decide +kernel
  refine ⟨hval, ?_⟩
  intro u₁ u₂ hcov
  rw [hval, ← hlb]
  exact expectedReturnTime_ge_two_E_abs oneSided2Dist u₁ u₂ hcov

/-! ### Example 4: Asynchronous Check-Ins Strictly Beat Synchronized Check-Ins (`[-3, 3]`) -/

def asyncBeatsSyncProb (x : ℤ) : ℚ :=
  if x = -3 then 9 / 46
  else if x = -2 then 2 / 46
  else if x = -1 then 15 / 46
  else if x = 1 then 4 / 46
  else if x = 2 then 13 / 46
  else if x = 3 then 3 / 46
  else 0

def asyncBeatsSyncDist : DiscreteDist (-3, 3) where
  prob := asyncBeatsSyncProb
  h_le := by decide
  nonneg := fun x => by unfold asyncBeatsSyncProb; split_ifs <;> norm_num
  support := fun x hx => by
    unfold asyncBeatsSyncProb
    have h1 : x ≠ -3 := by omega
    have h2 : x ≠ -2 := by omega
    have h3 : x ≠ -1 := by omega
    have h4 : x ≠ 1 := by omega
    have h5 : x ≠ 2 := by omega
    have h6 : x ≠ 3 := by omega
    simp [h1, h2, h3, h4, h5, h6]
  sum_one := by decide +kernel

/-- Synchronized check-ins achieve `127/23 ≈ 5.5217`, whereas the asynchronous wave pair
`([(3, 0)], [(1, 0), (2, 0), (3, 0)])` achieves `117/23 ≈ 5.0870`! -/
theorem async_strictly_beats_sync :
    (syncDPTableSolve asyncBeatsSyncDist).optExpectedTime = 127 / 23 ∧
    expectedReturnTime asyncBeatsSyncDist
      (leftWaveToTraj [(3, 0)]) (rightWaveToTraj [(1, 0), (2, 0), (3, 0)]) = 117 / 23 ∧
    (117 : ℚ) / 23 < 127 / 23 := by
  decide +kernel

end FindingRandomParticle.TwoPeople
