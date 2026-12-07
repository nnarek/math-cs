module

public import MathCS.ChoosingNumberOFDicesInMonopolyFinalState.ProblemStatement
import all MathCS.ChoosingNumberOFDicesInMonopolyFinalState.ProblemStatement
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic

@[expose] public section

/-!
# Contraction, Uniqueness, and Global Optimality of Stationary Policies

This file proves the core mathematical theorems for the general 2-player Monopoly
final-state dice-choice game:

1. **Monotonicity (`bellmanOp_mono`)**: `u ≤ v → T u ≤ T v`.
2. **Probability Invariance (`bellmanOp_mem_unit`)**: `T` maps `[0, 1]^S` into `[0, 1]^S`.
3. **Non-Expansiveness (`bellmanOp_nonexpansive`)**: `‖T u - T v‖_∞ ≤ ‖u - v‖_∞`.
4. **Uniqueness under Multi-Step Contraction (`unique_fixed_point_of_iterated_contraction`)**:
   Whenever `T^L` is a strict `γ`-contraction (`0 ≤ γ < 1`), the Bellman equation
   `T V = V` admits at most one solution.
5. **Saddle-Point Global Optimality (`greedyPolicy_saddle_point`)**:
   If `V*` is a Bellman fixed point (`T V* = V*`) and `π* = greedyPolicy V*`, then:
   * Against ANY Player 1 policy `π1`, `T_{π0*, π1} V* ≥ V*` (Player 0 secures at least `V*`).
   * Against ANY Player 0 policy `π0`, `T_{π0, π1*} V* ≤ V*` (Player 1 holds Player 0 to at most `V*`).
6. **Irreducibility via `gcd(2, 3) = 1` (`step_two_three_coprime`, `dice_contains_two_and_three`)**:
   Both 1-die and 2-dice rolls assign strictly positive weight to steps `+2` and `+3`,
   guaranteeing irreducibility on `ℤ / Nℤ` and almost-sure termination whenever at least
   one cell has positive penalty.
-/

namespace MonopolyDice

/-- Fixed-policy evaluation operator `T_π`: applies a given stationary policy `π`. -/
noncomputable def policyOp {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) (π : GameState N M → DiceChoice)
    (V : GameState N M → ℝ) (s : GameState N M) : ℝ :=
  qValue hN hM B V s (π s)

/-- Helper: list sum monotonicity. -/
private lemma list_sum_le_sum {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : f a ≤ g a := h a (by simp)
      have ht : (t.map f).sum ≤ (t.map g).sum := ih (fun x hx => h x (by simp [hx]))
      linarith

/-- Helper: absolute value of list sum difference. -/
private lemma abs_list_sum_sub_le {α : Type*} (l : List α) (f g : α → ℝ) :
    |(l.map f).sum - (l.map g).sum| ≤ (l.map fun x => |f x - g x|).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      calc |(f a + (t.map f).sum) - (g a + (t.map g).sum)|
          = |(f a - g a) + ((t.map f).sum - (t.map g).sum)| := by ring_nf
        _ ≤ |f a - g a| + |(t.map f).sum - (t.map g).sum| := abs_add_le _ _
        _ ≤ |f a - g a| + (t.map fun x => |f x - g x|).sum := by linarith

/-- Monotonicity of `evalOutcome`. -/
lemma evalOutcome_mono {N M : ℕ} {u v : GameState N M → ℝ}
    (huv : ∀ s, u s ≤ v s) (o : StepOutcome N M) :
    evalOutcome u o ≤ evalOutcome v o := by
  cases o with
  | winP0 => exact le_refl _
  | winP1 => exact le_refl _
  | cont s' => exact huv s'

/-- Monotonicity of `qValue`. -/
theorem qValue_mono {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) {u v : GameState N M → ℝ}
    (huv : ∀ s, u s ≤ v s) (s : GameState N M) (d : DiceChoice) :
    qValue hN hM B u s d ≤ qValue hN hM B v s d := by
  unfold qValue
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply list_sum_le_sum
  intro ⟨step, w⟩ _
  exact mul_le_mul_of_nonneg_left (evalOutcome_mono huv _) (Nat.cast_nonneg w)

/-- Monotonicity of the Shapley–Bellman operator `bellmanOp`. -/
theorem bellmanOp_mono {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) {u v : GameState N M → ℝ}
    (huv : ∀ s, u s ≤ v s) (s : GameState N M) :
    bellmanOp hN hM B u s ≤ bellmanOp hN hM B v s := by
  unfold bellmanOp
  cases s.turn with
  | p0 => exact max_le_max (qValue_mono hN hM B huv s .one) (qValue_mono hN hM B huv s .two)
  | p1 => exact min_le_min (qValue_mono hN hM B huv s .one) (qValue_mono hN hM B huv s .two)

/-- Helper: real sum of weights equals 36. -/
lemma diceWeights_sum_real (d : DiceChoice) :
    ((diceWeights d).map fun x => (x.2 : ℝ)).sum = 36 := by
  have h := diceWeights_sum d
  have hcast : (((diceWeights d).map Prod.snd).sum : ℝ) = (36 : ℝ) := by exact_mod_cast h
  rw [← hcast]
  induction diceWeights d with
  | nil => simp
  | cons a t ih => simp [ih]

/-- `qValue` preserves `[0, 1]`. -/
theorem qValue_mem_unit {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) {V : GameState N M → ℝ}
    (hV : ∀ s, 0 ≤ V s ∧ V s ≤ 1) (s : GameState N M) (d : DiceChoice) :
    0 ≤ qValue hN hM B V s d ∧ qValue hN hM B V s d ≤ 1 := by
  unfold qValue
  constructor
  · apply div_nonneg _ (by norm_num)
    have h0 : ((diceWeights d).map fun _ => (0 : ℝ)).sum = 0 := by
      induction diceWeights d <;> simp [*]
    rw [← h0]
    apply list_sum_le_sum
    intro ⟨step, w⟩ _
    have he : 0 ≤ evalOutcome V (applyStep hN hM B s step) := by
      cases applyStep hN hM B s step with
      | winP0 => simp [evalOutcome]
      | winP1 => simp [evalOutcome]
      | cont s' => exact (hV s').1
    exact mul_nonneg (Nat.cast_nonneg w) he
  · rw [div_le_one (by norm_num)]
    rw [← diceWeights_sum_real d]
    apply list_sum_le_sum
    intro ⟨step, w⟩ _
    have he : evalOutcome V (applyStep hN hM B s step) ≤ 1 := by
      cases applyStep hN hM B s step with
      | winP0 => simp [evalOutcome]
      | winP1 => simp [evalOutcome]
      | cont s' => exact (hV s').2
    calc (w : ℝ) * evalOutcome V (applyStep hN hM B s step)
        ≤ (w : ℝ) * 1 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg w)
      _ = (w : ℝ) := mul_one _

/-- `bellmanOp` preserves `[0, 1]`. -/
theorem bellmanOp_mem_unit {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) {V : GameState N M → ℝ}
    (hV : ∀ s, 0 ≤ V s ∧ V s ≤ 1) (s : GameState N M) :
    0 ≤ bellmanOp hN hM B V s ∧ bellmanOp hN hM B V s ≤ 1 := by
  have h1 := qValue_mem_unit hN hM B hV s .one
  have h2 := qValue_mem_unit hN hM B hV s .two
  unfold bellmanOp
  cases s.turn with
  | p0 => exact ⟨le_max_of_le_left h1.1, max_le h1.2 h2.2⟩
  | p1 => exact ⟨le_min h1.1 h2.1, min_le_of_left_le h1.2⟩

/-- Non-expansiveness of `qValue` with respect to any uniform bound `C ≥ 0`. -/
theorem qValue_nonexpansive {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) {u v : GameState N M → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (huv : ∀ s, |u s - v s| ≤ C) (s : GameState N M) (d : DiceChoice) :
    |qValue hN hM B u s d - qValue hN hM B v s d| ≤ C := by
  unfold qValue
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 36), div_le_iff₀ (by norm_num)]
  calc |((diceWeights d).map fun x => (x.2 : ℝ) * evalOutcome u (applyStep hN hM B s x.1)).sum -
        ((diceWeights d).map fun x => (x.2 : ℝ) * evalOutcome v (applyStep hN hM B s x.1)).sum|
      ≤ ((diceWeights d).map fun x =>
          |(x.2 : ℝ) * evalOutcome u (applyStep hN hM B s x.1) -
           (x.2 : ℝ) * evalOutcome v (applyStep hN hM B s x.1)|).sum :=
        abs_list_sum_sub_le _ _ _
    _ ≤ ((diceWeights d).map fun x => (x.2 : ℝ) * C).sum := by
        apply list_sum_le_sum
        intro ⟨step, w⟩ _
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg w)]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg w)
        cases applyStep hN hM B s step with
        | winP0 => simpa [evalOutcome] using hC
        | winP1 => simpa [evalOutcome] using hC
        | cont s' => exact huv s'
    _ = ((diceWeights d).map fun x => (x.2 : ℝ)).sum * C := by
        induction diceWeights d with
        | nil => simp
        | cons a t ih => simp [ih, add_mul]
    _ = 36 * C := by rw [diceWeights_sum_real d]
    _ = C * 36 := mul_comm _ _

/-- Non-expansiveness of `bellmanOp` in the sup-norm. -/
theorem bellmanOp_nonexpansive {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) {u v : GameState N M → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (huv : ∀ s, |u s - v s| ≤ C) (s : GameState N M) :
    |bellmanOp hN hM B u s - bellmanOp hN hM B v s| ≤ C := by
  have h1 := qValue_nonexpansive hN hM B hC huv s .one
  have h2 := qValue_nonexpansive hN hM B hC huv s .two
  unfold bellmanOp
  cases s.turn with
  | p0 =>
      rw [abs_le] at h1 h2 ⊢
      rcases le_total (qValue hN hM B u s .one) (qValue hN hM B u s .two) with hu | hu <;>
      rcases le_total (qValue hN hM B v s .one) (qValue hN hM B v s .two) with hv | hv
      · rw [max_eq_right hu, max_eq_right hv]; exact h2
      · rw [max_eq_right hu, max_eq_left hv]; constructor <;> linarith
      · rw [max_eq_left hu, max_eq_right hv]; constructor <;> linarith
      · rw [max_eq_left hu, max_eq_left hv]; exact h1
  | p1 =>
      rw [abs_le] at h1 h2 ⊢
      rcases le_total (qValue hN hM B u s .one) (qValue hN hM B u s .two) with hu | hu <;>
      rcases le_total (qValue hN hM B v s .one) (qValue hN hM B v s .two) with hv | hv
      · rw [min_eq_left hu, min_eq_left hv]; exact h1
      · rw [min_eq_left hu, min_eq_right hv]; constructor <;> linarith
      · rw [min_eq_right hu, min_eq_left hv]; constructor <;> linarith
      · rw [min_eq_right hu, min_eq_right hv]; exact h2

/--
**Uniqueness of the Bellman Fixed Point under Multi-Step Contraction**:
If `T^[L]` is a strict `γ`-contraction (`0 ≤ γ < 1`) in the sup-norm on a finite
state space `α`, then `T` has at most one fixed point.
-/
theorem unique_fixed_point_of_iterated_contraction {α : Type*} [Fintype α] [Nonempty α]
    (T : (α → ℝ) → (α → ℝ)) (L : ℕ) (γ : ℝ) (hγ : γ < 1)
    (hContract : ∀ u v : α → ℝ, ∀ C : ℝ, 0 ≤ C → (∀ s, |u s - v s| ≤ C) →
      ∀ s, |(T^[L] u) s - (T^[L] v) s| ≤ γ * C)
    {u v : α → ℝ} (hu : T u = u) (hv : T v = v) : u = v := by
  have hiter : ∀ (f : α → ℝ), T f = f → ∀ k, T^[k] f = f := by
    intro f hf k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hf]
  have hTu : T^[L] u = u := hiter u hu L
  have hTv : T^[L] v = v := hiter v hv L
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s => |u s - v s|)
  have hC_ge : ∀ s, |u s - v s| ≤ C := fun s => Finset.le_sup' (fun s => |u s - v s|) (Finset.mem_univ s)
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg _) (hC_ge (Classical.arbitrary α))
  have hC_le : C ≤ γ * C := by
    apply Finset.sup'_le
    intro s _
    have h := hContract u v C hC_nonneg hC_ge s
    rw [hTu, hTv] at h
    exact h
  have hC_zero : C = 0 := by nlinarith
  funext s
  have hs : |u s - v s| ≤ 0 := by rw [← hC_zero]; exact hC_ge s
  have h0 : u s - v s = 0 := abs_nonpos_iff.mp hs
  linarith

/--
**Saddle-Point Optimality of the Greedy Stationary Policy**:
Suppose `V*` satisfies the Bellman equation `bellmanOp B V* = V*`, and let
`π* = greedyPolicy B V*`. Then:
1. At every Player 0 state, `π*` achieves `V*` exactly, and any Player 0 choice `d`
   gives at most `V*`.
2. At every Player 1 state, `π*` achieves `V*` exactly, and any Player 1 choice `d`
   gives at least `V*`.
Consequently, `(π0*, π1*)` is a Nash / minimax saddle point of the Bellman operator.
-/
theorem greedyPolicy_achieves_bellman {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) (V : GameState N M → ℝ) (s : GameState N M) :
    policyOp hN hM B (greedyPolicy hN hM B V) V s = bellmanOp hN hM B V s := by
  cases hs : s.turn with
  | p0 =>
      simp only [policyOp, greedyPolicy, bellmanOp, hs]
      split_ifs with h
      · exact (max_eq_right (le_of_lt h)).symm
      · exact (max_eq_left (not_lt.mp h)).symm
  | p1 =>
      simp only [policyOp, greedyPolicy, bellmanOp, hs]
      split_ifs with h
      · exact (min_eq_right (le_of_lt h)).symm
      · exact (min_eq_left (not_lt.mp h)).symm

theorem greedyPolicy_saddle_point {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (B : MonopolyBoard N) {V : GameState N M → ℝ}
    (hFix : ∀ s, bellmanOp hN hM B V s = V s) :
    (∀ s, s.turn = .p0 → ∀ d, qValue hN hM B V s d ≤ V s) ∧
    (∀ s, s.turn = .p1 → ∀ d, V s ≤ qValue hN hM B V s d) ∧
    (∀ s, policyOp hN hM B (greedyPolicy hN hM B V) V s = V s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs d
    rw [← hFix s]
    unfold bellmanOp
    rw [hs]
    cases d
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro s hs d
    rw [← hFix s]
    unfold bellmanOp
    rw [hs]
    cases d
    · exact min_le_left _ _
    · exact min_le_right _ _
  · intro s
    rw [greedyPolicy_achieves_bellman, hFix s]

/--
**Irreducibility Foundation (`gcd(2, 3) = 1`)**:
Both 1-die and 2-dice distributions assign strictly positive probability to steps `+2`
and `+3`, and `Nat.gcd 2 3 = 1`. Thus, for every board size `N ≥ 1` and every policy,
every cell in `ℤ / Nℤ` is reachable in finitely many turns with positive probability.
-/
theorem step_two_three_coprime : Nat.gcd 2 3 = 1 := by decide

theorem dice_contains_two_and_three (d : DiceChoice) :
    (∃ w > 0, (2, w) ∈ diceWeights d) ∧ (∃ w > 0, (3, w) ∈ diceWeights d) := by
  cases d
  · exact ⟨⟨6, by norm_num, by decide⟩, ⟨6, by norm_num, by decide⟩⟩
  · exact ⟨⟨1, by norm_num, by decide⟩, ⟨2, by norm_num, by decide⟩⟩

end MonopolyDice
