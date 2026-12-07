module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# 2-Player Monopoly Final-State Optimal Dice Choice: Problem Statement

This file formalizes the 2-player Monopoly final-state stochastic game:
* Circular board of `N ≥ 1` cells; each cell `i : Fin N` has fixed integer penalty
  `penalties i : ℕ` and fixed owner `owners i : Player`.
* Total money `M = m0 + m1` is strictly conserved (rent transfers directly from the
  landing player to the cell's owner; no Passing-GO bonus).
* On each turn, the active player chooses `DiceChoice.one` (uniform on `{1..6}`) or
  `DiceChoice.two` (sum of two independent 6-sided dice on `{2..12}`).
* Turn always alternates (no doubles extra turn, no jail).
* Bankruptcy occurs immediately when a player with money `m` lands on an opponent's
  cell with penalty `p ≥ m` (`m ≤ p`). Infinite play awards `0` win probability to both.

## Main Definitions & Theorems
* `GameState N M` — finite non-terminal state `(pos0, pos1, m0, turn)` with `1 ≤ m0 ≤ M - 1`.
* `card_gameState` — exact cardinality `|GameState N M| = 2 * N * N * (M - 1)`, proving
  that despite unbounded turn horizons, the state space is strictly finite.
* `dice1Dist`, `dice2Dist` — exact probability distributions with proved sum-to-1 lemmas.
* `qValue`, `bellmanOp`, `greedyPolicy` — Shapley–Bellman minimax operator for Player 0's
  optimal winning probability.
-/

namespace MonopolyDice

/-- The two players in the final-state Monopoly game. -/
inductive Player : Type
  | p0
  | p1
  deriving DecidableEq, Repr

namespace Player

/-- Switch to the opposing player. -/
def other : Player → Player
  | p0 => p1
  | p1 => p0

@[simp] lemma other_other (p : Player) : p.other.other = p := by
  cases p <;> rfl

instance : Fintype Player where
  elems := {Player.p0, Player.p1}
  complete := by intro p; cases p <;> simp

@[simp] lemma card_player : Fintype.card Player = 2 := rfl

end Player

/-- The sole strategic decision available at each turn: throw 1 die or 2 dice. -/
inductive DiceChoice : Type
  | one
  | two
  deriving DecidableEq, Repr

/-- Fixed final-state Monopoly board of `N` cells. -/
structure MonopolyBoard (N : ℕ) where
  penalties : Fin N → ℕ
  owners : Fin N → Player

/--
A non-terminal game state for total conserved money `M ≥ 2`.
Player 0's money is `m0 = m0Idx.val + 1 ∈ {1, ..., M - 1}`, and
Player 1's money is `m1 = M - m0 ∈ {1, ..., M - 1}`.
-/
structure GameState (N M : ℕ) where
  pos0 : Fin N
  pos1 : Fin N
  m0Idx : Fin (M - 1)
  turn : Player
  deriving DecidableEq

namespace GameState

/-- Player 0's current money `m0 ∈ {1, ..., M - 1}`. -/
def money0 {N M : ℕ} (s : GameState N M) : ℕ := s.m0Idx.val + 1

/-- Player 1's current money `m1 = M - m0 ∈ {1, ..., M - 1}`. -/
def money1 {N M : ℕ} (s : GameState N M) : ℕ := M - s.money0

/-- Money conservation invariant: `money0 s + money1 s = M` whenever `M ≥ 2`. -/
theorem money_conserved {N M : ℕ} (hM : 2 ≤ M) (s : GameState N M) :
    s.money0 + s.money1 = M := by
  unfold money1 money0
  have := s.m0Idx.isLt
  omega

/-- Bijection between `GameState N M` and `Fin N × Fin N × Fin (M - 1) × Player`. -/
def equivProd (N M : ℕ) :
    GameState N M ≃ Fin N × Fin N × Fin (M - 1) × Player where
  toFun s := (s.pos0, s.pos1, s.m0Idx, s.turn)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv x := by rcases x with ⟨a, b, c, d⟩; rfl

instance (N M : ℕ) : Fintype (GameState N M) :=
  Fintype.ofEquiv _ (equivProd N M).symm

/--
**Finite State Space Theorem**:
Because rent transfers conserve total money `M = m0 + m1`, the set of non-terminal
states is strictly finite of cardinality `2 * N * N * (M - 1)`.
-/
theorem card_gameState (N M : ℕ) :
    Fintype.card (GameState N M) = 2 * N * N * (M - 1) := by
  rw [Fintype.card_congr (equivProd N M)]
  simp only [Fintype.card_prod, Fintype.card_fin, Player.card_player]
  ring

end GameState

/-- Exact 1-die distribution: `(step, weight)` out of `36`. -/
def dice1Weights : List (ℕ × ℕ) :=
  [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6)]

/-- Exact 2-dice distribution: `(step, weight)` out of `36`. -/
def dice2Weights : List (ℕ × ℕ) :=
  [(2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6),
   (8, 5), (9, 4), (10, 3), (11, 2), (12, 1)]

/-- Select the weight list for a dice choice. -/
def diceWeights : DiceChoice → List (ℕ × ℕ)
  | .one => dice1Weights
  | .two => dice2Weights

theorem dice1Weights_sum : (dice1Weights.map Prod.snd).sum = 36 := by decide
theorem dice2Weights_sum : (dice2Weights.map Prod.snd).sum = 36 := by decide

private theorem diceWeights_sum (d : DiceChoice) : (diceWeights d |>.map Prod.snd).sum = 36 := by
  cases d
  · exact dice1Weights_sum
  · exact dice2Weights_sum

/-- Outcome of a single dice roll from a non-terminal state. -/
inductive StepOutcome (N M : ℕ) : Type
  | winP0
  | winP1
  | cont (next : GameState N M)

/-- Deterministic state transition given a concrete dice sum `step : ℕ`. -/
def applyStep {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) (s : GameState N M) (step : ℕ) : StepOutcome N M :=
  match s.turn with
  | .p0 =>
      let npos0 : Fin N := ⟨(s.pos0.val + step) % N, Nat.mod_lt _ hN⟩
      if B.owners npos0 = .p1 then
        let p := B.penalties npos0
        if h : s.money0 ≤ p then
          .winP1
        else
          have hnm : s.money0 - p - 1 < M - 1 := by
            have := s.m0Idx.isLt; unfold GameState.money0 at *; omega
          .cont ⟨npos0, s.pos1, ⟨s.money0 - p - 1, hnm⟩, .p1⟩
      else
        .cont ⟨npos0, s.pos1, s.m0Idx, .p1⟩
  | .p1 =>
      let npos1 : Fin N := ⟨(s.pos1.val + step) % N, Nat.mod_lt _ hN⟩
      if B.owners npos1 = .p0 then
        let p := B.penalties npos1
        if h : s.money1 ≤ p then
          .winP0
        else
          have hnm : s.money0 + p - 1 < M - 1 := by
            have := s.m0Idx.isLt; dsimp only [GameState.money1, GameState.money0] at *; omega
          .cont ⟨s.pos0, npos1, ⟨s.money0 + p - 1, hnm⟩, .p0⟩
      else
        .cont ⟨s.pos0, npos1, s.m0Idx, .p0⟩

/-- Evaluate a `StepOutcome` using continuation value function `V : GameState N M → ℝ`. -/
def evalOutcome {N M : ℕ} (V : GameState N M → ℝ) : StepOutcome N M → ℝ
  | .winP0 => 1
  | .winP1 => 0
  | .cont s' => V s'

/--
One-step Q-value `Q(s, d; V)`: expected Player 0 winning probability if the active player
throws `d` dice from state `s` and continuation values are given by `V`.
-/
noncomputable def qValue {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) (V : GameState N M → ℝ)
    (s : GameState N M) (d : DiceChoice) : ℝ :=
  ((diceWeights d).map fun ⟨step, w⟩ =>
      (w : ℝ) * evalOutcome V (applyStep hN hM B s step)).sum / 36

/--
Shapley–Bellman optimality operator `T`:
Player 0 maximizes `Q(s, d; V)`; Player 1 minimizes `Q(s, d; V)` (equivalently maximizes `1 - Q`).
-/
noncomputable def bellmanOp {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) (V : GameState N M → ℝ) (s : GameState N M) : ℝ :=
  match s.turn with
  | .p0 => max (qValue hN hM B V s .one) (qValue hN hM B V s .two)
  | .p1 => min (qValue hN hM B V s .one) (qValue hN hM B V s .two)

/-- Greedy stationary deterministic dice policy induced by value function `V`. -/
noncomputable def greedyPolicy {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) (V : GameState N M → ℝ) (s : GameState N M) : DiceChoice :=
  match s.turn with
  | .p0 => if qValue hN hM B V s .two > qValue hN hM B V s .one then .two else .one
  | .p1 => if qValue hN hM B V s .two < qValue hN hM B V s .one then .two else .one

end MonopolyDice
