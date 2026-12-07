module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.ENNReal.Operations
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Alpern's Symmetric Rendezvous Problem on the Line

Formalization of Steve Alpern's (1995) symmetric rendezvous-search problem on `ℤ`
(equivalently `ℝ` by the Han–Du–Vera–Zuluaga 2008 grid-strategy dominance theorem),
structured in the Palomar Registry style (`PALOMAR-2026-12-05-000052`).

## Problem Setup
Two indistinguishable agents start at `-1` and `+1` on `ℤ` (initial separation `2`).
Neither agent knows:
1. which starting cell (`-1` or `+1`) it occupies, or
2. which direction is positive (`+1`) vs. negative (`-1`).

Both agents execute the same (possibly randomized) strategy `σ`, moving `±1` per
unit time step. Meeting occurs at the first time `t : ℕ` when both occupy the same
integer cell (since separation starts at `2` and changes by `0` or `±2` per step,
agents cannot pass each other without coinciding at an integer step).

## Main Definitions
- `Dir`: an agent's private orientation (`pos` or `neg`).
- `Path`: a deterministic infinite walk `ℕ → Bool` (`true` = `+1`, `false` = `-1`).
- `meetTime`: first meeting time in `ℕ∞` given two paths and a relative orientation.
- `Strategy`: a finitely supported probability distribution over `Path`.
- `minimaxTime`: worst-case expected meeting time over adversary configurations.
- `R_sym`: the undirected symmetric rendezvous value `inf_σ minimaxTime σ`.
- `R_dir`: the directed-line symmetric rendezvous value (known common direction,
  unknown starting cell), satisfying `R_dir ≤ R_sym`.
-/

set_option autoImplicit false

namespace MathCS.SymmetricRendezvous

/-- Relative orientation between the two agents' private coordinate frames. -/
inductive Dir : Type
  | same : Dir
  | opp  : Dir
  deriving DecidableEq, Repr

instance : Fintype Dir where
  elems := {Dir.same, Dir.opp}
  complete x := by cases x <;> simp

/-- A single step in an agent's private coordinate frame (`true` = `+1`, `false` = `-1`). -/
def stepVal (b : Bool) : ℤ := if b then 1 else -1

/-- A deterministic walk in an agent's private frame. -/
abbrev Path := ℕ → Bool

/-- Cumulative displacement of path `p` after `t` steps. -/
def disp (p : Path) : ℕ → ℤ
  | 0 => 0
  | t + 1 => disp p t + stepVal (p t)

/-- Signed separation between Agent 2 (starting at `+1`) and Agent 1 (starting at `-1`)
after `t` steps, when Agent 2's private frame has relative orientation `d` to Agent 1's. -/
def sep (d : Dir) (p₁ p₂ : Path) (t : ℕ) : ℤ :=
  match d with
  | Dir.same => 2 + disp p₂ t - disp p₁ t
  | Dir.opp  => 2 - disp p₂ t - disp p₁ t

/-- Parity invariant: the separation between the two agents is always even.
In particular, they can never cross past each other without meeting at an integer step. -/
theorem even_sep (d : Dir) (p₁ p₂ : Path) (t : ℕ) : Even (sep d p₁ p₂ t) := by
  induction t with
  | zero =>
    cases d <;> exact ⟨1, by simp [sep, disp]⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩
    cases d with
    | same =>
      simp only [sep, disp] at hk ⊢
      cases h₁ : p₁ n <;> cases h₂ : p₂ n <;> simp [stepVal, h₁, h₂]
      · exact ⟨k, by linarith⟩
      · exact ⟨k + 1, by linarith⟩
      · exact ⟨k - 1, by linarith⟩
      · exact ⟨k, by linarith⟩
    | opp =>
      simp only [sep, disp] at hk ⊢
      cases h₁ : p₁ n <;> cases h₂ : p₂ n <;> simp [stepVal, h₁, h₂]
      · exact ⟨k + 1, by linarith⟩
      · exact ⟨k, by linarith⟩
      · exact ⟨k, by linarith⟩
      · exact ⟨k - 1, by linarith⟩

/-- Predicate: agents following `p₁, p₂` with relative orientation `d` meet at time `t`. -/
def meetsAt (d : Dir) (p₁ p₂ : Path) (t : ℕ) : Prop :=
  sep d p₁ p₂ t = 0

/-- First meeting time in `ℕ∞` (`⊤` if they never meet). -/
noncomputable def meetTime (d : Dir) (p₁ p₂ : Path) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ t : ℕ, n = (t : ℕ∞) ∧ meetsAt d p₁ p₂ t }

/-- No deterministic symmetric strategy can guarantee meeting when orientations match:
if both agents follow the same path `p` with `Dir.same`, their separation stays `2` forever. -/
theorem deterministic_impossible (p : Path) (t : ℕ) : ¬ meetsAt Dir.same p p t := by
  simp [meetsAt, sep]

/-- Corollary: `meetTime Dir.same p p = ⊤` for every deterministic path `p`. -/
theorem deterministic_meetTime_top (p : Path) : meetTime Dir.same p p = ⊤ := by
  unfold meetTime
  have hEmpty : { n : ℕ∞ | ∃ t : ℕ, n = (t : ℕ∞) ∧ meetsAt Dir.same p p t } = ∅ := by
    ext n
    simp [deterministic_impossible]
  rw [hEmpty, sInf_empty]

/-- Cast `ℕ∞` to `ENNReal` preserving `⊤`. -/
noncomputable def enatToENNReal (n : ℕ∞) : ENNReal :=
  match n with
  | ⊤ => ⊤
  | (k : ℕ) => (k : ENNReal)

/-- A finitely supported randomized symmetric strategy: a finite list of paths with
non-negative real probabilities summing to `1`. -/
structure Strategy where
  support : List Path
  probs : List ℝ
  len_eq : support.length = probs.length
  nonneg : ∀ p ∈ probs, 0 ≤ p
  sum_one : probs.sum = 1

/-- Expected meeting time of strategy `σ` under fixed relative orientation `d`. -/
noncomputable def expectedMeetTimeDir (σ : Strategy) (d : Dir) : ENNReal :=
  ((List.range σ.support.length).map fun i =>
    ((List.range σ.support.length).map fun j =>
      ENNReal.ofReal (σ.probs.getD i 0 * σ.probs.getD j 0) *
      enatToENNReal (meetTime d (σ.support.getD i (fun _ => true))
                                (σ.support.getD j (fun _ => true)))).sum).sum

/-- Expected meeting time under uniformly random relative orientation (`1/2` same, `1/2` opp). -/
noncomputable def expectedMeetTimeUniform (σ : Strategy) : ENNReal :=
  (expectedMeetTimeDir σ Dir.same + expectedMeetTimeDir σ Dir.opp) / 2

/-- Minimax expected meeting time over the two adversary relative orientations. -/
noncomputable def minimaxTime (σ : Strategy) : ENNReal :=
  max (expectedMeetTimeDir σ Dir.same) (expectedMeetTimeDir σ Dir.opp)

/-- Symmetry lemma: if a strategy is orientation-balanced (equal expected meeting time
under `Dir.same` and `Dir.opp`), its minimax time equals its uniform-orientation expectation. -/
theorem minimax_eq_uniform_of_sym (σ : Strategy)
    (hbal : expectedMeetTimeDir σ Dir.same = expectedMeetTimeDir σ Dir.opp) :
    minimaxTime σ = expectedMeetTimeUniform σ := by
  unfold minimaxTime expectedMeetTimeUniform
  rw [hbal, max_self]
  have h2 : (2 : ENNReal) ≠ 0 := by norm_num
  have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
  rw [← two_mul, mul_comm (2 : ENNReal), ENNReal.mul_div_cancel_right h2 h2top]

/-- The undirected symmetric rendezvous value `R^s` (Alpern 1995):
infimum of `minimaxTime σ` over all randomized strategies `σ`. -/
noncomputable def R_sym : ENNReal :=
  sInf { v : ENNReal | ∃ σ : Strategy, v = minimaxTime σ }

/-- The directed-line symmetric rendezvous value `R_U` (known common orientation `Dir.same`,
unknown starting cell): infimum of `expectedMeetTimeDir σ Dir.same` over all strategies `σ`. -/
noncomputable def R_dir : ENNReal :=
  sInf { v : ENNReal | ∃ σ : Strategy, v = expectedMeetTimeDir σ Dir.same }

/-- Fundamental ordering: knowing the common orientation can only help (`R_dir ≤ R_sym`). -/
theorem R_dir_le_R_sym : R_dir ≤ R_sym := by
  unfold R_dir R_sym
  apply le_sInf
  rintro v ⟨σ, rfl⟩
  exact le_trans (sInf_le ⟨σ, rfl⟩) (le_max_left _ _)

/-- Any strategy `σ` certifies an upper bound on `R_sym`. -/
theorem R_sym_le_of_strategy (σ : Strategy) : R_sym ≤ minimaxTime σ :=
  sInf_le ⟨σ, rfl⟩

/-- Any uniform lower bound across all strategies certifies a lower bound on `R_sym`. -/
theorem le_R_sym_of_forall (c : ENNReal) (h : ∀ σ : Strategy, c ≤ minimaxTime σ) :
    c ≤ R_sym := by
  unfold R_sym
  apply le_sInf
  rintro v ⟨σ, rfl⟩
  exact h σ

end MathCS.SymmetricRendezvous
