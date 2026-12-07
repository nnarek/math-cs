module

public import MathCS.ButterCuts.ProblemStatement
import all MathCS.ButterCuts.ProblemStatement
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Optimal Linear (Straight-Line) Butter-Cutting Algorithms and Proofs

This file proves exact optimality theorems for straight-line (axis-aligned grid) cuts
of an `a × b × c` rectangular butter block into `n` equal pieces:

1. **Continuous AM–GM Lower Bound (`gridCutArea_ge_amgm`, zero `sorry`)**:
   For every axis-aligned grid cut `(k1, k2, k3)` with `k1 * k2 * k3 = n`,
     `gridCutArea B g ≥ 3 * B.volume^(2/3) * n^(1/3) - (ab + bc + ca)`.
2. **Exact Cube-Achievability (`gridCutArea_eq_amgm_of_cubes`, zero `sorry`)**:
   Whenever `a / k1 = b / k2 = c / k3` (every sub-piece is a cube), equality holds tightly,
   certifying global optimality over all axis-aligned grid cuts without even enumerating!
3. **Exact Computable Discrete Grid-Cut Algorithm (`bestGridCut`, `bestGridCut_optimal`, zero `sorry`)**:
   Enumerating all positive integer factorizations `k1 * k2 * k3 = n` (`factorizations3 n`)
   and returning the minimizer of `gridCutAreaQ` is provably globally optimal among all
   axis-aligned straight-line grid cuts for EVERY `(a, b, c)` and EVERY `n ≥ 1`.
-/

namespace ButterCuts

/-! ### 1. Exact Continuous AM–GM Lower Bound for Axis-Aligned Grid Cuts -/

/-- Ideal continuous AM–GM lower bound for axis-aligned grid cuts:
    `3 * V^(2/3) * n^(1/3) - (ab + bc + ca)`. -/
noncomputable def amgmGridBound (B : ButterBox) (n : ℕ) : ℝ :=
  3 * (B.volume ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((1 : ℝ) / 3)) - B.halfOuterArea

/--
**AM–GM Lower Bound for Straight-Line Grid Cuts**:
For any rectangular butter block `B` and any valid grid cut `g : GridCut n`,
  `amgmGridBound B n ≤ gridCutArea B g`.
-/
theorem gridCutArea_ge_amgm (B : ButterBox) {n : ℕ} (hn : 0 < n) (g : GridCut n) :
    amgmGridBound B n ≤ gridCutArea B g := by
  rw [gridCutArea_eq_volume_form]
  unfold amgmGridBound
  have hV : 0 < B.volume := B.volume_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx : 0 ≤ (g.k1 : ℝ) / B.a := le_of_lt (div_pos (Nat.cast_pos.mpr g.hk1) B.ha)
  have hy : 0 ≤ (g.k2 : ℝ) / B.b := le_of_lt (div_pos (Nat.cast_pos.mpr g.hk2) B.hb)
  have hz : 0 ≤ (g.k3 : ℝ) / B.c := le_of_lt (div_pos (Nat.cast_pos.mpr g.hk3) B.hc)
  have h3 := Real.geom_mean_le_arith_mean3_weighted
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    hx hy hz (by norm_num : (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1)
  have hprod_eq : ((g.k1 : ℝ) / B.a) * ((g.k2 : ℝ) / B.b) * ((g.k3 : ℝ) / B.c) = (n : ℝ) / B.volume := by
    unfold ButterBox.volume
    have hprod : (g.k1 : ℝ) * (g.k2 : ℝ) * (g.k3 : ℝ) = (n : ℝ) := by
      exact_mod_cast g.prod_eq
    have ha : B.a ≠ 0 := ne_of_gt B.ha
    have hb : B.b ≠ 0 := ne_of_gt B.hb
    have hc : B.c ≠ 0 := ne_of_gt B.hc
    field_simp
    linarith
  have hlhs :
      ((g.k1 : ℝ) / B.a) ^ ((1 : ℝ) / 3) * ((g.k2 : ℝ) / B.b) ^ ((1 : ℝ) / 3) *
        ((g.k3 : ℝ) / B.c) ^ ((1 : ℝ) / 3) =
      ((n : ℝ) / B.volume) ^ ((1 : ℝ) / 3) := by
    rw [← Real.mul_rpow hx hy, ← Real.mul_rpow (mul_nonneg hx hy) hz, hprod_eq]
  rw [hlhs] at h3
  have hsum : 3 * ((n : ℝ) / B.volume) ^ ((1 : ℝ) / 3) ≤
      (g.k1 : ℝ) / B.a + (g.k2 : ℝ) / B.b + (g.k3 : ℝ) / B.c := by
    linarith
  have hmul : B.volume * (3 * ((n : ℝ) / B.volume) ^ ((1 : ℝ) / 3)) ≤
      B.volume * ((g.k1 : ℝ) / B.a + (g.k2 : ℝ) / B.b + (g.k3 : ℝ) / B.c) :=
    mul_le_mul_of_nonneg_left hsum (le_of_lt hV)
  have hpow : B.volume * ((n : ℝ) / B.volume) ^ ((1 : ℝ) / 3) =
      (B.volume ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [Real.div_rpow (le_of_lt hnR) (le_of_lt hV)]
    have hV_split : B.volume = B.volume ^ ((2 : ℝ) / 3) * B.volume ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hV]
      norm_num
    have hV13_ne : B.volume ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hV _)
    calc B.volume * ((n : ℝ) ^ ((1 : ℝ) / 3) / B.volume ^ ((1 : ℝ) / 3))
        = (B.volume ^ ((2 : ℝ) / 3) * B.volume ^ ((1 : ℝ) / 3)) *
            ((n : ℝ) ^ ((1 : ℝ) / 3) / B.volume ^ ((1 : ℝ) / 3)) := by rw [← hV_split]
      _ = (B.volume ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((1 : ℝ) / 3)) := by field_simp
  linarith

/--
**Exact Cube Optimality**:
Whenever a grid cut `g : GridCut n` produces exact cubes (`a / k1 = b / k2 = c / k3 = s`),
its cut area equals `amgmGridBound B n`, so it is globally optimal over all axis-aligned grid cuts.
-/
theorem gridCutArea_eq_amgm_of_cubes (B : ButterBox) {n : ℕ} (hn : 0 < n) (g : GridCut n)
    (s : ℝ) (hs : 0 < s)
    (h1 : B.a = (g.k1 : ℝ) * s) (h2 : B.b = (g.k2 : ℝ) * s) (h3 : B.c = (g.k3 : ℝ) * s) :
    gridCutArea B g = amgmGridBound B n := by
  rw [gridCutArea_eq_volume_form]
  unfold amgmGridBound
  have hprod : (g.k1 : ℝ) * (g.k2 : ℝ) * (g.k3 : ℝ) = (n : ℝ) := by
    exact_mod_cast g.prod_eq
  have hV : B.volume = (n : ℝ) * s ^ 3 := by
    unfold ButterBox.volume
    rw [h1, h2, h3]
    calc (g.k1 : ℝ) * s * ((g.k2 : ℝ) * s) * ((g.k3 : ℝ) * s)
        = ((g.k1 : ℝ) * (g.k2 : ℝ) * (g.k3 : ℝ)) * s ^ 3 := by ring
      _ = (n : ℝ) * s ^ 3 := by rw [hprod]
  have hk1 : (g.k1 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr g.hk1)
  have hk2 : (g.k2 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr g.hk2)
  have hk3 : (g.k3 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr g.hk3)
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hsum : (g.k1 : ℝ) / B.a + (g.k2 : ℝ) / B.b + (g.k3 : ℝ) / B.c = 3 / s := by
    rw [h1, h2, h3]
    field_simp
    ring
  rw [hsum, hV]
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs3 : (0 : ℝ) ≤ s ^ 3 := pow_nonneg (le_of_lt hs) 3
  have hpow : ((n : ℝ) * s ^ 3) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) * s ^ 2 := by
    rw [Real.mul_rpow hnR hs3]
    have hs_pow : (s ^ 3) ^ ((2 : ℝ) / 3) = s ^ 2 := by
      rw [← Real.rpow_natCast s 3, ← Real.rpow_mul (le_of_lt hs)]
      norm_num
    rw [hs_pow]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (n : ℝ) ^ ((2 : ℝ) / 3) * s ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 3)
        = ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) * s ^ 2 := by ring
      _ = (n : ℝ) ^ (((2 : ℝ) / 3) + ((1 : ℝ) / 3)) * s ^ 2 := by rw [← Real.rpow_add hn_pos]
      _ = (n : ℝ) * s ^ 2 := by norm_num
  rw [mul_assoc (3 : ℝ), hpow]
  field_simp

/-! ### 2. Exact Computable Discrete Algorithm Over `ℚ` and Unconditional Optimality -/

/-- Exact rational internal cut area for dimensions `(a, b, c)` and grid `(k1, k2, k3)`. -/
def gridCutAreaQ (a b c : ℚ) (k1 k2 k3 : ℕ) : ℚ :=
  ((k1 : ℚ) - 1) * (b * c) + ((k2 : ℚ) - 1) * (a * c) + ((k3 : ℚ) - 1) * (a * b)

/-- Enumerate all positive integer triples `(k1, k2, k3)` with `k1 * k2 * k3 = n`. -/
def factorizations3 (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range n).map (· + 1)).flatMap fun k1 =>
    if n % k1 = 0 then
      let m := n / k1
      ((List.range m).map (· + 1)).filterMap fun k2 =>
        if m % k2 = 0 then some (k1, k2, m / k2) else none
    else []

/-- Exact algorithm returning the minimum-area axis-aligned grid cut `(k1, k2, k3)` for `n ≥ 1`. -/
def bestGridCut (a b c : ℚ) (n : ℕ) : ℕ × ℕ × ℕ :=
  match factorizations3 n with
  | [] => (n, 1, 1)
  | h :: t =>
      t.foldl
        (fun best cur =>
          if gridCutAreaQ a b c cur.1 cur.2.1 cur.2.2 <
             gridCutAreaQ a b c best.1 best.2.1 best.2.2
          then cur else best)
        h

/-- Completeness of `factorizations3`: every valid `GridCut n` appears in `factorizations3 n`. -/
theorem mem_factorizations3_of_gridCut {n : ℕ} (g : GridCut n) :
    (g.k1, g.k2, g.k3) ∈ factorizations3 n := by
  unfold factorizations3
  have hk1_le : g.k1 ≤ n := by
    have h23 : 1 ≤ g.k2 * g.k3 := Nat.mul_pos g.hk2 g.hk3
    calc g.k1 = g.k1 * 1 := (Nat.mul_one _).symm
      _ ≤ g.k1 * (g.k2 * g.k3) := Nat.mul_le_mul_left g.k1 h23
      _ = g.k1 * g.k2 * g.k3 := (Nat.mul_assoc _ _ _).symm
      _ = n := g.prod_eq
  have hk1p : 0 < g.k1 := g.hk1
  have hk2p : 0 < g.k2 := g.hk2
  have hk3p : 0 < g.k3 := g.hk3
  have hn_eq : n = g.k1 * (g.k2 * g.k3) := by
    rw [← mul_assoc]
    exact g.prod_eq.symm
  have hmod1 : n % g.k1 = 0 := Nat.mod_eq_zero_of_dvd ⟨g.k2 * g.k3, hn_eq⟩
  have hdiv1 : n / g.k1 = g.k2 * g.k3 := Nat.div_eq_of_eq_mul_right hk1p hn_eq
  have hk2_le : g.k2 ≤ g.k2 * g.k3 := Nat.le_mul_of_pos_right g.k2 hk3p
  have hmod2 : (g.k2 * g.k3) % g.k2 = 0 := Nat.mul_mod_right g.k2 g.k3
  have hdiv2 : (g.k2 * g.k3) / g.k2 = g.k3 := Nat.mul_div_cancel_left g.k3 hk2p
  rw [List.mem_flatMap]
  refine ⟨g.k1, ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨g.k1 - 1, List.mem_range.mpr (by omega), by omega⟩
  · simp only [hmod1, ↓reduceIte, hdiv1, List.mem_filterMap]
    refine ⟨g.k2, ?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨g.k2 - 1, List.mem_range.mpr (by omega), by omega⟩
    · simp [hmod2, hdiv2]

/-- Helper lemma: `List.foldl` minimum is ≤ initial element and ≤ every element in the list. -/
private lemma foldl_min_le {α : Type*} (f : α → ℚ) :
    ∀ (l : List α) (init : α),
      f (l.foldl (fun best cur => if f cur < f best then cur else best) init) ≤ f init ∧
        ∀ x ∈ l, f (l.foldl (fun best cur => if f cur < f best then cur else best) init) ≤ f x
  | [], init => ⟨le_rfl, by simp⟩
  | a :: t, init => by
      dsimp only [List.foldl]
      set next := if f a < f init then a else init
      have ih := foldl_min_le f t next
      have hnext_init : f next ≤ f init := by
        dsimp only [next]; split_ifs with h <;> linarith
      have hnext_a : f next ≤ f a := by
        dsimp only [next]; split_ifs with h <;> linarith
      refine ⟨le_trans ih.1 hnext_init, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact le_trans ih.1 hnext_a
      · exact ih.2 x hxt

/--
**Global Optimality of `bestGridCut` over ALL Axis-Aligned Straight-Line Grid Cuts**:
For any rational dimensions `(a, b, c)` and any valid `g : GridCut n`, the triple
`b* = bestGridCut a b c n` satisfies `gridCutAreaQ a b c b* ≤ gridCutAreaQ a b c g`.
-/
theorem bestGridCut_optimal (a b c : ℚ) {n : ℕ} (g : GridCut n) :
    let best := bestGridCut a b c n
    gridCutAreaQ a b c best.1 best.2.1 best.2.2 ≤ gridCutAreaQ a b c g.k1 g.k2 g.k3 := by
  have hmem := mem_factorizations3_of_gridCut g
  dsimp only [bestGridCut]
  cases hlist : factorizations3 n with
  | nil =>
      rw [hlist] at hmem
      simp at hmem
  | cons hd tl =>
      rw [hlist] at hmem
      have hmin := foldl_min_le (fun p : ℕ × ℕ × ℕ => gridCutAreaQ a b c p.1 p.2.1 p.2.2) tl hd
      rcases List.mem_cons.mp hmem with heq | htl
      · subst heq
        exact hmin.1
      · exact hmin.2 (g.k1, g.k2, g.k3) htl

end ButterCuts
