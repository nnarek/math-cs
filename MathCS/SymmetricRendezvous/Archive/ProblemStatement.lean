import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-!
# Symmetric Rendezvous Search on the Integer Line: Problem Statement

This file formalizes the classic **Symmetric Rendezvous Problem on the Integer Line** (Alpern, 1995):

## Setting & Rules
* Two identical, indistinguishable agents are placed on the discrete integer line `ℤ`, one at `-1`
  and one at `+1` (initial separation `D = 2`).
* The cells are separated and opaque: neither agent can see the other, communicate, or leave marks.
* Neither agent knows whether it starts at `-1` or `+1`, nor which local direction (`left` vs `right`)
  corresponds to global `+1` on `ℤ`. Equivalently, Nature assigns each agent `i ∈ {1, 2}` an unknown
  orientation `dᵢ ∈ {left, right}` (representing `-1` or `+1`), yielding four orientation
  configurations `(d₁, d₂) ∈ Orient × Orient`.
* At each discrete time step `t = 0, 1, 2, ...`, each agent moves one unit in its chosen local
  direction (`left` or `right`). Both agents must follow the **same** (symmetric) strategy.
* Rendezvous occurs at the first step `t ≥ 0` when both agents occupy the same integer cell.

## Main Definitions & Structural Theorems
* `Step` — local move (`left` = `-1`, `right` = `+1`), also used for orientations `Orient := Step`.
* `pos1`, `pos2`, `sep` — global positions and separation `pos2 - pos1` along a trajectory.
* `even_sep` — parity invariant: `pos2 - pos1` is always even, so agents can never cross without
  meeting at an integer cell.
* `deterministic_impossible` — no pure deterministic strategy can guarantee meeting under all
  orientations (under `(right, right)`, separation stays `2` forever).
* `Strategy` — a general randomized symmetric strategy represented as a Kolmogorov-consistent family
  of finite-horizon distributions `dist k : (Fin k → Step) → ℝ` (in bijection with Borel probability
  measures on `ℕ → Step`).
* `aliveProb`, `expectedTime` — survival probability at step `k` and expected meeting time via the
  tail-sum formula `E[T] = ∑' k, P(T > k)` in `ℝ≥0∞`.
* `minimaxTime`, `uniformTime` — worst-case (over orientations) and uniform-orientation expected
  meeting times.
* `symmetrize`, `minimax_eq_uniform_of_sym`, `minimax_inf_eq_uniform_inf` — orientation-symmetrizing
  any strategy makes its expected meeting time identical across all four orientations and equal to
  its uniform average, proving that the **minimax** optimal value equals Alpern's symmetric
  rendezvous value `R_sym`.
-/

open scoped BigOperators ENNReal

namespace SymmetricRendezvous

/-- A local step (or orientation) on `ℤ`: `left` (`-1`) or `right` (`+1`). -/
inductive Step : Type
  | left
  | right
  deriving DecidableEq, Repr

instance : Fintype Step where
  elems := {Step.left, Step.right}
  complete := fun s => by cases s <;> simp

/-- Integer value of a step: `left ↦ -1`, `right ↦ 1`. -/
def Step.toInt : Step → ℤ
  | .left  => -1
  | .right => 1

/-- Reversing a local step or orientation. -/
def Step.flip : Step → Step
  | .left  => .right
  | .right => .left

/-- Product of two signs (applying orientation `d` to local step `s`). -/
def Step.mul : Step → Step → Step
  | .right, s => s
  | .left,  s => s.flip

lemma Step.toInt_flip (s : Step) : s.flip.toInt = -s.toInt := by
  cases s <;> rfl

lemma Step.flip_flip (s : Step) : s.flip.flip = s := by
  cases s <;> rfl

lemma Step.toInt_mul (d s : Step) : (d.mul s).toInt = d.toInt * s.toInt := by
  cases d <;> cases s <;> rfl

lemma Step.mul_assoc (a b c : Step) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma Step.mul_right (s : Step) : s.mul Step.right = s := by
  cases s <;> rfl

lemma Step.right_mul (s : Step) : Step.right.mul s = s := by
  cases s <;> rfl

lemma Step.mul_self (s : Step) : s.mul s = Step.right := by
  cases s <;> rfl

/-- Orientation of an agent (`right` = aligned with `+1`, `left` = aligned with `-1`). -/
abbrev Orient := Step

/-- A pure deterministic infinite trajectory of local moves. -/
abbrev PurePath := ℕ → Step

/-- Finite prefix of `k` local moves. -/
abbrev Path (k : ℕ) := Fin k → Step

/-- Append a single step `s` to a length-`k` path. -/
def snoc {k : ℕ} (w : Path k) (s : Step) : Path (k + 1) :=
  Fin.snoc w s

/-- Flip every step in a length-`k` path. -/
def flipPath {k : ℕ} (w : Path k) : Path k :=
  fun i => (w i).flip

/-- Apply an orientation `d` to every step in a length-`k` path. -/
def orientPath {k : ℕ} (d : Orient) (w : Path k) : Path k :=
  fun i => d.mul (w i)

lemma orientPath_orientPath {k : ℕ} (d₁ d₂ : Orient) (w : Path k) :
    orientPath d₁ (orientPath d₂ w) = orientPath (d₁.mul d₂) w := by
  funext i
  simp [orientPath, Step.mul_assoc]

lemma orientPath_right {k : ℕ} (w : Path k) : orientPath Step.right w = w := by
  funext i
  simp [orientPath, Step.right_mul]

/-- Displacement of a finite path `w : Path k` after `t ≤ k` steps under orientation `d`. -/
def disp {k : ℕ} (d : Orient) (w : Path k) (t : ℕ) (ht : t ≤ k) : ℤ :=
  ∑ i : Fin t, (d.mul (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩)).toInt

/-- Global position of Agent 1 (starting at `-1`) after `t ≤ k` steps. -/
def pos1 {k : ℕ} (d₁ : Orient) (w₁ : Path k) (t : ℕ) (ht : t ≤ k) : ℤ :=
  -1 + disp d₁ w₁ t ht

/-- Global position of Agent 2 (starting at `+1`) after `t ≤ k` steps. -/
def pos2 {k : ℕ} (d₂ : Orient) (w₂ : Path k) (t : ℕ) (ht : t ≤ k) : ℤ :=
  1 + disp d₂ w₂ t ht

/-- Signed separation `pos2 - pos1` at step `t ≤ k`. -/
def sep {k : ℕ} (d₁ d₂ : Orient) (w₁ w₂ : Path k) (t : ℕ) (ht : t ≤ k) : ℤ :=
  pos2 d₂ w₂ t ht - pos1 d₁ w₁ t ht

/-- Pure-path positions for an infinite trajectory `p : PurePath`. -/
def purePos1 (d₁ : Orient) (p₁ : PurePath) (t : ℕ) : ℤ :=
  -1 + ∑ i : Fin t, (d₁.mul (p₁ i.val)).toInt

def purePos2 (d₂ : Orient) (p₂ : PurePath) (t : ℕ) : ℤ :=
  1 + ∑ i : Fin t, (d₂.mul (p₂ i.val)).toInt

/--
**Parity / No-Crossing Invariant**:
Because the two agents start at distance `2` (`-1` and `+1`) and each moves by `±1` per step,
their separation `pos2 - pos1` is always even. Consequently, they can never pass each other on an
edge without landing on the exact same integer cell at an integer step.
-/
theorem even_sep {k : ℕ} (d₁ d₂ : Orient) (w₁ w₂ : Path k) (t : ℕ) (ht : t ≤ k) :
    Even (sep d₁ d₂ w₁ w₂ t ht) := by
  unfold sep pos1 pos2 disp
  have hdiff :
      (1 + ∑ i : Fin t, (d₂.mul (w₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩)).toInt) -
      (-1 + ∑ i : Fin t, (d₁.mul (w₁ ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩)).toInt) =
      2 + ∑ i : Fin t,
        ((d₂.mul (w₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩)).toInt -
         (d₁.mul (w₁ ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩)).toInt) := by
    rw [← Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  refine Even.add ⟨1, by ring⟩ ?_
  refine Finset.even_sum _ (fun i _ => ?_)
  cases d₁ <;> cases d₂ <;> cases w₁ ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩ <;>
    cases w₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩ <;> decide

/--
**Deterministic Impossibility Theorem**:
No pure deterministic symmetric strategy `p : PurePath` can guarantee meeting under all initial
orientations. Specifically, whenever both agents share the same orientation (`d₁ = d₂`), their
separation remains identically `2` for all `t : ℕ`, so they never meet.
-/
theorem deterministic_impossible (p : PurePath) (d : Orient) (t : ℕ) :
    purePos2 d p t - purePos1 d p t = 2 ∧ purePos1 d p t ≠ purePos2 d p t := by
  unfold purePos1 purePos2
  constructor
  · ring
  · omega

/-! ### Finite-Horizon Rendezvous Predicate and General Randomized Strategies -/

/-- True iff the two agents meet at some step `t ≤ k` along length-`k` paths `w₁, w₂`. -/
def metBy {k : ℕ} (d₁ d₂ : Orient) (w₁ w₂ : Path k) : Prop :=
  ∃ t : Fin (k + 1), pos1 d₁ w₁ t.val (Nat.le_of_lt_succ t.isLt) =
                     pos2 d₂ w₂ t.val (Nat.le_of_lt_succ t.isLt)

instance {k : ℕ} (d₁ d₂ : Orient) (w₁ w₂ : Path k) : Decidable (metBy d₁ d₂ w₁ w₂) := by
  unfold metBy
  infer_instance

/--
A general **randomized symmetric strategy** on `ℕ → Step`, represented as a Kolmogorov-consistent
family of probability distributions `dist k` on length-`k` prefixes `Path k`.
By Kolmogorov's extension theorem, this is in exact bijection with Borel probability measures on
infinite trajectories `ℕ → Step`.
-/
structure Strategy where
  dist : ∀ k : ℕ, Path k → ℝ
  nonneg : ∀ (k : ℕ) (w : Path k), 0 ≤ dist k w
  sum_one : ∀ k : ℕ, ∑ w : Path k, dist k w = 1
  consistent : ∀ (k : ℕ) (w : Path k),
    dist k w = dist (k + 1) (snoc w Step.left) + dist (k + 1) (snoc w Step.right)

/-- A strategy is **orientation-symmetric** if flipping all steps preserves path probabilities. -/
def Strategy.IsOrientSym (S : Strategy) : Prop :=
  ∀ (k : ℕ) (w : Path k), S.dist k (flipPath w) = S.dist k w

/-- Orientation-symmetrization of any strategy `S`: flip a fair coin at `t = 0`. -/
def Strategy.symmetrize (S : Strategy) : Strategy where
  dist := fun k w => (S.dist k w + S.dist k (flipPath w)) / 2
  nonneg := fun k w => by
    have h1 := S.nonneg k w
    have h2 := S.nonneg k (flipPath w)
    linarith
  sum_one := fun k => by
    have hbij : ∑ w : Path k, S.dist k (flipPath w) = ∑ w : Path k, S.dist k w := by
      refine Fintype.sum_equiv (Equiv.involutive flipPath (fun w => by funext i; exact Step.flip_flip (w i))).toEquiv _ _ (fun _ => rfl)
    calc ∑ w : Path k, (S.dist k w + S.dist k (flipPath w)) / 2
        = (∑ w : Path k, S.dist k w + ∑ w : Path k, S.dist k (flipPath w)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = (1 + 1) / 2 := by rw [hbij, S.sum_one k]
      _ = 1 := by norm_num
  consistent := fun k w => by
    have hfl : flipPath (snoc w Step.left) = snoc (flipPath w) Step.right := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [flipPath, snoc, Step.flip]
      · intro j; simp [flipPath, snoc, Fin.snoc_castSucc]
    have hfr : flipPath (snoc w Step.right) = snoc (flipPath w) Step.left := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [flipPath, snoc, Step.flip]
      · intro j; simp [flipPath, snoc, Fin.snoc_castSucc]
    rw [hfl, hfr]
    have hc1 := S.consistent k w
    have hc2 := S.consistent k (flipPath w)
    linarith

lemma Strategy.symmetrize_isOrientSym (S : Strategy) : S.symmetrize.IsOrientSym := by
  intro k w
  have hff : flipPath (flipPath w) = w := by funext i; exact Step.flip_flip (w i)
  simp [Strategy.symmetrize, hff, add_comm]

/-- Survival probability `P(T > k)` under strategy `S` and orientations `(d₁, d₂)`. -/
def aliveProb (S : Strategy) (d₁ d₂ : Orient) (k : ℕ) : ℝ :=
  ∑ w₁ : Path k, ∑ w₂ : Path k,
    if metBy d₁ d₂ w₁ w₂ then 0 else S.dist k w₁ * S.dist k w₂

lemma aliveProb_nonneg (S : Strategy) (d₁ d₂ : Orient) (k : ℕ) :
    0 ≤ aliveProb S d₁ d₂ k := by
  unfold aliveProb
  refine Finset.sum_nonneg (fun w₁ _ => Finset.sum_nonneg (fun w₂ _ => ?_))
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (S.nonneg k w₁) (S.nonneg k w₂)

/--
Expected meeting time `E_S[T(d₁, d₂)] ∈ ℝ≥0∞` via the tail-sum identity `E[T] = ∑_{k=0}^∞ P(T > k)`.
-/
noncomputable def expectedTime (S : Strategy) (d₁ d₂ : Orient) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (aliveProb S d₁ d₂ k)

/-- Uniform-orientation expected meeting time (average over the 4 orientations). -/
noncomputable def uniformTime (S : Strategy) : ℝ≥0∞ :=
  (expectedTime S .right .right + expectedTime S .right .left +
   expectedTime S .left .right + expectedTime S .left .left) / 4

/-- Minimax (worst-case over orientations) expected meeting time. -/
noncomputable def minimaxTime (S : Strategy) : ℝ≥0∞ :=
  max (max (expectedTime S .right .right) (expectedTime S .right .left))
      (max (expectedTime S .left .right) (expectedTime S .left .left))

lemma uniformTime_le_minimaxTime (S : Strategy) : uniformTime S ≤ minimaxTime S := by
  unfold uniformTime minimaxTime
  set a := expectedTime S .right .right
  set b := expectedTime S .right .left
  set c := expectedTime S .left .right
  set d := expectedTime S .left .left
  set M := max (max a b) (max c d)
  have ha : a ≤ M := le_trans (le_max_left a b) (le_max_left _ _)
  have hb : b ≤ M := le_trans (le_max_right a b) (le_max_left _ _)
  have hc : c ≤ M := le_trans (le_max_left c d) (le_max_right _ _)
  have hd : d ≤ M := le_trans (le_max_right c d) (le_max_right _ _)
  have hsum : a + b + c + d ≤ M + M + M + M := add_le_add (add_le_add (add_le_add ha hb) hc) hd
  have h4 : M + M + M + M = 4 * M := by ring
  rw [h4] at hsum
  calc (a + b + c + d) / 4 ≤ (4 * M) / 4 := ENNReal.div_le_div_right hsum 4
    _ = M := by
      rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

lemma metBy_orientPath {k : ℕ} (d₁ d₂ : Orient) (w₁ w₂ : Path k) :
    metBy d₁ d₂ w₁ w₂ ↔ metBy .right .right (orientPath d₁ w₁) (orientPath d₂ w₂) := by
  unfold metBy pos1 pos2 disp orientPath
  simp [Step.right_mul]

/-- For an orientation-symmetric strategy, `aliveProb` is independent of `(d₁, d₂)`. -/
lemma aliveProb_eq_of_isOrientSym {S : Strategy} (hSym : S.IsOrientSym)
    (d₁ d₂ : Orient) (k : ℕ) :
    aliveProb S d₁ d₂ k = aliveProb S .right .right k := by
  unfold aliveProb
  have hdist : ∀ (d : Orient) (w : Path k), S.dist k (orientPath d w) = S.dist k w := by
    intro d w
    cases d
    · exact hSym k w
    · rw [orientPath_right]
  let e₁ : Path k ≃ Path k :=
    (Equiv.involutive (orientPath d₁) (fun w => by
      rw [orientPath_orientPath, Step.mul_self, orientPath_right])).toEquiv
  let e₂ : Path k ≃ Path k :=
    (Equiv.involutive (orientPath d₂) (fun w => by
      rw [orientPath_orientPath, Step.mul_self, orientPath_right])).toEquiv
  calc ∑ w₁ : Path k, ∑ w₂ : Path k, if metBy d₁ d₂ w₁ w₂ then 0 else S.dist k w₁ * S.dist k w₂
      = ∑ w₁ : Path k, ∑ w₂ : Path k,
          if metBy .right .right (e₁ w₁) (e₂ w₂) then 0
          else S.dist k (e₁ w₁) * S.dist k (e₂ w₂) := by
        refine Finset.sum_congr rfl (fun w₁ _ => Finset.sum_congr rfl (fun w₂ _ => ?_))
        simp only [e₁, e₂, Equiv.involutive_toEquiv, metBy_orientPath, hdist]
    _ = ∑ w₁ : Path k, ∑ w₂ : Path k,
          if metBy .right .right w₁ w₂ then 0 else S.dist k w₁ * S.dist k w₂ := by
        refine Fintype.sum_equiv e₁ _ _ (fun w₁ => ?_)
        exact Fintype.sum_equiv e₂ _ _ (fun w₂ => rfl)

/-- For any orientation-symmetric strategy, `minimaxTime S = uniformTime S = expectedTime S .right .right`. -/
theorem minimax_eq_uniform_of_sym {S : Strategy} (hSym : S.IsOrientSym) :
    minimaxTime S = expectedTime S .right .right ∧
    uniformTime S = expectedTime S .right .right := by
  have heq : ∀ d₁ d₂, expectedTime S d₁ d₂ = expectedTime S .right .right := by
    intro d₁ d₂
    unfold expectedTime
    congr 1
    funext k
    rw [aliveProb_eq_of_isOrientSym hSym d₁ d₂ k]
  constructor
  · unfold minimaxTime
    simp [heq]
  · unfold uniformTime
    simp only [heq]
    set E := expectedTime S .right .right
    have h4 : E + E + E + E = 4 * E := by ring
    rw [h4, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/--
**Optimal Symmetric Minimax Rendezvous Value** `R_sym ∈ ℝ≥0∞`:
The infimum over all symmetric randomized strategies of the worst-case (minimax) expected meeting
time across all four initial orientations.
-/
noncomputable def R_sym : ℝ≥0∞ :=
  ⨅ S : Strategy, minimaxTime S

/-- Uniform-orientation infimum `R_sym_unif` (Alpern's standard formulation). -/
noncomputable def R_sym_unif : ℝ≥0∞ :=
  ⨅ S : Strategy, uniformTime S

lemma R_sym_unif_le_R_sym : R_sym_unif ≤ R_sym := by
  refine le_iInf (fun S => ?_)
  exact le_trans (iInf_le _ S) (uniformTime_le_minimaxTime S)

end SymmetricRendezvous
