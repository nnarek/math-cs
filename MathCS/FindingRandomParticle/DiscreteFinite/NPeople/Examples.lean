module

public import MathCS.FindingRandomParticle.DiscreteFinite.NPeople.OptimalSolver

@[expose] public section

/-!
# Concrete Verified Examples for N-Person 1D Particle Search

Demonstrates the exact `N`-to-`2` collapse across `N = 2, 3, 5` searchers:
1. **Uniform on `[-1, 1]`**: optimal expected return time `4/3 = 2 * E[|X|]` (hits the
   wireless lower bound) via `L = [-1, 1]`, `R = [1, -1]`, Agents `2..N-1` idle at `0`.
2. **One-sided on `[2, 4]`** (`p(2)=1/4, p(3)=1/2, p(4)=1/4`): optimal expected return
   time `6 = 2 * E[|X|]` via `L = []`, `R = [1, 1, 1, 1, -1, -1, -1, -1]`.
3. **Asymmetric on `[-1, 2]`** (`p(-1)=1/2, p(1)=1/4, p(2)=1/4`): optimal expected return
   time `3` via `L = [-1, 1]`, `R = [1, -1, 1, 1, -1, -1]` (checking in at `0` after depth `1`
   strictly beats going straight to `2`, which costs `7/2`).
4. **Symmetric Binomial on `[-5, 5]`** (`X = B - 5, B ~ Binomial(10, 1/2)`): solved in
   milliseconds via `syncDPTableSolve`, giving optimal rounds
   `[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5)]` and expected return time `955/256 ≈ 3.7305`
   for EVERY `N ≥ 2`.
-/

namespace FindingRandomParticle.NPeople.Examples

/-- Example 1: Uniform distribution on `{-1, 0, 1}`. -/
def uniformNeg1Pos1 : DiscreteDist (-1, 1) where
  prob := fun x => if x = -1 ∨ x = 0 ∨ x = 1 then 1 / 3 else 0
  nonneg := by intro x; split_ifs <;> norm_num
  support_subset := by
    intro x hx
    dsimp only at hx
    split_ifs with h
    · rcases h with rfl | rfl | rfl <;> norm_num at hx
    · rfl
  sum_one := by decide +kernel

/-- Left unit excursion `0 → -1 → 0`. -/
def trajL1 : ParityTraj := rayTrip 1 (-1) (Or.inl rfl)

/-- Right unit excursion `0 → +1 → 0`. -/
def trajR1 : ParityTraj := rayTrip 1 1 (Or.inr rfl)

/-- For `N = 2`, `embedTwo 2 trajL1 trajR1` achieves `4/3`, matching `2 * E[|X|]`. -/
theorem uniformNeg1Pos1_N2_cost :
    expectedReturnTimeN uniformNeg1Pos1 (embedTwo 2 trajL1 trajR1) = 4 / 3 := by
  decide +kernel

/-- For `N = 5`, `embedTwo 5 trajL1 trajR1` (Agents 2, 3, 4 idle at `0`) achieves the exact same `4/3`. -/
theorem uniformNeg1Pos1_N5_cost :
    expectedReturnTimeN uniformNeg1Pos1 (embedTwo 5 trajL1 trajR1) = 4 / 3 := by
  decide +kernel

/-- Because `2 * E[|X|] = 4/3`, `embedTwo N trajL1 trajR1` is unconditionally globally optimal
    for EVERY `N ≥ 2` directly by the wireless lower bound! -/
theorem uniformNeg1Pos1_lower_bound :
    2 * expectedAbsDist uniformNeg1Pos1 = 4 / 3 := by
  decide +kernel

/-- Example 2: One-sided distribution on `{2, 3, 4}` with weights `1/4, 1/2, 1/4`. -/
def oneSided2to4 : DiscreteDist (2, 4) where
  prob := fun x =>
    if x = 2 then 1 / 4
    else if x = 3 then 1 / 2
    else if x = 4 then 1 / 4
    else 0
  nonneg := by intro x; split_ifs <;> norm_num
  support_subset := by
    intro x hx
    dsimp only at hx
    split_ifs <;> first | rfl | (subst_vars; norm_num at hx)
  sum_one := by decide +kernel

def trajR4 : ParityTraj := rayTrip 4 1 (Or.inr rfl)

theorem oneSided2to4_N3_cost :
    expectedReturnTimeN oneSided2to4 (embedTwo 3 idleTraj trajR4) = 6 := by
  decide +kernel

theorem oneSided2to4_lower_bound :
    2 * expectedAbsDist oneSided2to4 = 6 := by
  decide +kernel

/-- Example 3: Asymmetric distribution on `{-1, 1, 2}` with weights `1/2, 1/4, 1/4`. -/
def asymmetricNeg1Pos2 : DiscreteDist (-1, 2) where
  prob := fun x =>
    if x = -1 then 1 / 2
    else if x = 1 then 1 / 4
    else if x = 2 then 1 / 4
    else 0
  nonneg := by intro x; split_ifs <;> norm_num
  support_subset := by
    intro x hx
    dsimp only at hx
    split_ifs <;> first | rfl | (subst_vars; norm_num at hx)
  sum_one := by decide +kernel

/-- Right trajectory `0 → 1 → 0 → 1 → 2 → 1 → 0` (check-in at `0` after depth 1). -/
def trajR1then2 : ParityTraj :=
  concatEven (rayTrip 1 1 (Or.inr rfl)) (rayTrip 2 1 (Or.inr rfl)) (by simp [rayTrip])

/-- Straight right trajectory `0 → 1 → 2 → 1 → 0` (no check-in). -/
def trajR2direct : ParityTraj := rayTrip 2 1 (Or.inr rfl)

theorem asymmetric_checkin_cost_N4 :
    expectedReturnTimeN asymmetricNeg1Pos2 (embedTwo 4 trajL1 trajR1then2) = 3 := by
  decide +kernel

theorem asymmetric_direct_cost_N4 :
    expectedReturnTimeN asymmetricNeg1Pos2 (embedTwo 4 trajL1 trajR2direct) = 7 / 2 := by
  decide +kernel

/-- Example 4: Shifted `Binomial(10, 1/2)` on `[-5, 5]` (highest probability at `0`). -/
def binomialNeg5Pos5 : DiscreteDist (-5, 5) where
  prob := fun x =>
    match x with
    | -5 => 1 / 1024
    | -4 => 10 / 1024
    | -3 => 45 / 1024
    | -2 => 120 / 1024
    | -1 => 210 / 1024
    |  0 => 252 / 1024
    |  1 => 210 / 1024
    |  2 => 120 / 1024
    |  3 => 45 / 1024
    |  4 => 10 / 1024
    |  5 => 1 / 1024
    |  _ => 0
  nonneg := by
    intro x
    split <;> norm_num
  support_subset := by
    intro x hx
    dsimp only at hx
    split <;> first | rfl | norm_num at hx
  sum_one := by decide +kernel

/-- Optimal synchronized check-in schedule on `Binomial(10, 1/2)` over `[-5, 5]`
    achieves `955 / 256 = 3.73046875` for every `N ≥ 2`. -/
theorem binomialNeg5Pos5_syncDP :
    syncDPTableSolve binomialNeg5Pos5 =
      (955 / 256, [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5)]) := by
  decide +kernel

end FindingRandomParticle.NPeople.Examples
