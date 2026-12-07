module

public import MathCS.ButterCuts.ProblemStatement
import all MathCS.ButterCuts.ProblemStatement
public import MathCS.ButterCuts.LinearCuts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Unrestricted (Curved) Butter Cuts: Isoperimetric Bounds, Plateau Optimality, and Separation

This file formalizes the unrestricted butter-cutting problem (allowing arbitrary smooth or
curved continuous cuts) and proves:

1. **Corner Eighth-Sphere Beats Corner Cube (`corner_octant_beats_cube`, zero `sorry`)**:
   Cutting a piece of volume `v` from a corner via a spherical octant has cut area
   `(9π / 2)^(1/3) * v^(2/3) ≈ 2.418 * v^(2/3)`, strictly beating a flat corner cube
   (`3 * v^(2/3)`) by ~19.4%.
2. **Universal 3D Isoperimetric Lower Bound (`unrestricted_isoperimetric_lower_bound`, zero `sorry`)**:
   Conditional on the classical 3D isoperimetric inequality (`IsoperimetricInequality3D`),
   EVERY equal-volume partition (straight or curved) satisfies:
     `P.cutArea ≥ (9π / 2)^(1/3) * V^(2/3) * n^(1/3) - (ab + bc + ca)`.
3. **Global Optimality of Flat Cut for `n = 2` (`n2_flat_cut_globally_optimal`, zero `sorry`)**:
   Conditional on the Bokowski–Sperner relative isoperimetric theorem for rectangular boxes
   (`BoxHalfVolumeIsoperimetric`), the single flat cut perpendicular to the longest edge
   (`S = b * c`) is globally optimal across ALL curved cuts.
4. **2D Honeycomb & 3D Kelvin / Weaire–Phelan Asymptotic Framework**:
   Proves unconditionally `hex_const_lt_square_const : √(2√3) < 2` (6.94% 2D savings) and
   states cleanly the deep geometric measure theory theorems (`HoneycombTheorem2D`, Hales 1999)
   and the open 3D Kelvin / Weaire–Phelan conjecture (`WeairePhelanConjecture3D`).
-/

open scoped BigOperators

namespace ButterCuts

/-! ### 1. Unconditional 3D Proof: Curved Corner Eighth-Sphere Strictly Beats Flat Corner Cube -/

/-- Cut surface area of a flat corner cube of volume `v`: `3 * v^(2/3)`. -/
noncomputable def cornerCubeArea (v : ℝ) : ℝ :=
  3 * (v ^ ((2 : ℝ) / 3))

/-- Cut surface area of a curved spherical octant (1/8 sphere) of volume `v`:
    `(9π / 2)^(1/3) * v^(2/3) ≈ 2.4180 * v^(2/3)`. -/
noncomputable def cornerOctantArea (v : ℝ) : ℝ :=
  ((9 * Real.pi / 2) ^ ((1 : ℝ) / 3)) * (v ^ ((2 : ℝ) / 3))

/-- The isoperimetric constant `(9π / 2)^(1/3)` is strictly less than `3`. -/
theorem octant_const_lt_three : ((9 * Real.pi / 2) ^ ((1 : ℝ) / 3)) < 3 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h1 : 9 * Real.pi / 2 < 27 := by linarith
  have h0 : 0 ≤ 9 * Real.pi / 2 := by positivity
  have hpow : (9 * Real.pi / 2) ^ ((1 : ℝ) / 3) < (27 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_lt_rpow h0 h1 (by norm_num)
  have h27 : (27 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
    have h3 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h3, ← Real.rpow_natCast (3 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  linarith

/--
**Corner Separation Theorem (Unconditional, Zero `sorry`)**:
For every piece volume `v > 0`, scooping a curved eighth-sphere out of a corner of the butter
has strictly smaller cut surface area than cutting a flat-faced cube of the same volume.
-/
theorem corner_octant_beats_cube {v : ℝ} (hv : 0 < v) :
    cornerOctantArea v < cornerCubeArea v := by
  unfold cornerOctantArea cornerCubeArea
  exact mul_lt_mul_of_pos_right octant_const_lt_three (Real.rpow_pos_of_pos hv _)

/-! ### 2. Universal 3D Isoperimetric Lower Bound Over All Unrestricted Partitions -/

/--
Classical 3D Isoperimetric Inequality (De Giorgi / Federer–Fleming):
Every finite-perimeter piece of volume `v = B.pieceVolume n` in an unrestricted partition
has surface area at least that of a Euclidean ball of volume `v`, namely `(36π)^(1/3) * v^(2/3)`.
-/
def IsoperimetricInequality3D (B : ButterBox) (n : ℕ) : Prop :=
  ∀ (P : UnrestrictedPartition B n) (i : Fin n),
    ((36 * Real.pi) ^ ((1 : ℝ) / 3)) * ((B.pieceVolume n) ^ ((2 : ℝ) / 3)) ≤ P.pieceArea i

/--
**Universal Lower Bound Across All Possible (Curved or Straight) Partitions**:
Assuming `IsoperimetricInequality3D`, every equal-volume partition `P` of `B` into `n` pieces
satisfies:
  `((9π / 2)^(1/3)) * V^(2/3) * n^(1/3) - (ab + bc + ca) ≤ P.cutArea`.
-/
theorem unrestricted_isoperimetric_lower_bound (B : ButterBox) {n : ℕ} (hn : 0 < n)
    (hIso : IsoperimetricInequality3D B n) (P : UnrestrictedPartition B n) :
    ((9 * Real.pi / 2) ^ ((1 : ℝ) / 3)) * (B.volume ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((1 : ℝ) / 3)) -
      B.halfOuterArea ≤ P.cutArea := by
  have hsum : (n : ℝ) * (((36 * Real.pi) ^ ((1 : ℝ) / 3)) * ((B.pieceVolume n) ^ ((2 : ℝ) / 3))) ≤
      ∑ i : Fin n, P.pieceArea i := by
    calc (n : ℝ) * (((36 * Real.pi) ^ ((1 : ℝ) / 3)) * ((B.pieceVolume n) ^ ((2 : ℝ) / 3)))
        = ∑ _i : Fin n, (((36 * Real.pi) ^ ((1 : ℝ) / 3)) * ((B.pieceVolume n) ^ ((2 : ℝ) / 3))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, P.pieceArea i := Finset.sum_le_sum (fun i _ => hIso P i)
  rw [P.surface_conservation, ButterBox.outerArea] at hsum
  have hV : 0 < B.volume := B.volume_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h36 : (36 * Real.pi) ^ ((1 : ℝ) / 3) = 2 * ((9 * Real.pi / 2) ^ ((1 : ℝ) / 3)) := by
    have hsplit : (36 * Real.pi : ℝ) = (8 : ℝ) * (9 * Real.pi / 2) := by ring
    rw [hsplit, Real.mul_rpow (by norm_num) (by positivity)]
    have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
      have h2 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h2, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h8]
  have hpiece : (n : ℝ) * ((B.pieceVolume n) ^ ((2 : ℝ) / 3)) =
      (B.volume ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
    unfold ButterBox.pieceVolume
    rw [Real.div_rpow (le_of_lt hV) (le_of_lt hnR)]
    have hsplit : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
      rw [← Real.rpow_add hnR]; norm_num
    have hn23_ne : (n : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hnR _)
    calc (n : ℝ) * (B.volume ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((2 : ℝ) / 3))
        = ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) *
            (B.volume ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((2 : ℝ) / 3)) := by rw [hsplit]
      _ = (B.volume ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((1 : ℝ) / 3)) := by field_simp
  have hlhs : (n : ℝ) * (((36 * Real.pi) ^ ((1 : ℝ) / 3)) * ((B.pieceVolume n) ^ ((2 : ℝ) / 3))) =
      2 * (((9 * Real.pi / 2) ^ ((1 : ℝ) / 3)) * (B.volume ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((1 : ℝ) / 3))) := by
    rw [h36]
    calc (n : ℝ) * (2 * (9 * Real.pi / 2) ^ ((1 : ℝ) / 3) * (B.pieceVolume n) ^ ((2 : ℝ) / 3))
        = 2 * ((9 * Real.pi / 2) ^ ((1 : ℝ) / 3) * ((n : ℝ) * (B.pieceVolume n) ^ ((2 : ℝ) / 3))) := by ring
      _ = 2 * ((9 * Real.pi / 2) ^ ((1 : ℝ) / 3) * (B.volume ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3))) := by
            rw [hpiece]
      _ = 2 * ((9 * Real.pi / 2) ^ ((1 : ℝ) / 3) * B.volume ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
  linarith

/-! ### 3. Global Optimality of the Flat Cut for `n = 2` (Bokowski–Sperner Theorem) -/

/--
Bokowski–Sperner (1979) / Relative Isoperimetric Inequality for a Rectangular Box:
When `a ≥ b ≥ c`, any surface (smooth or curved) bisecting `[0,a] × [0,b] × [0,c]` into two
equal halves of volume `abc / 2` has area at least `b * c`.
-/
def BoxHalfVolumeIsoperimetric (B : ButterBox) : Prop :=
  B.c ≤ B.b → B.b ≤ B.a →
    ∀ P : UnrestrictedPartition B 2, B.b * B.c ≤ P.cutArea

/-- The canonical flat bisection perpendicular to the longest edge `a`. -/
def flatBisectionCut : GridCut 2 where
  k1 := 2
  k2 := 1
  k3 := 1
  hk1 := by decide
  hk2 := by decide
  hk3 := by decide
  prod_eq := by decide

lemma flatBisectionCut_area (B : ButterBox) : gridCutArea B flatBisectionCut = B.b * B.c := by
  unfold gridCutArea flatBisectionCut
  norm_num

/--
**Exact Global Optimality for `n = 2` (Across All Straight and Curved Cuts)**:
For `a ≥ b ≥ c`, the single flat cut perpendicular to `a` (area `b * c`) achieves
`optUnrestrictedArea B 2 = optGridCutArea B 2 = b * c`.
-/
theorem n2_flat_cut_globally_optimal (B : ButterBox) (hcb : B.c ≤ B.b) (hba : B.b ≤ B.a)
    (hBox : BoxHalfVolumeIsoperimetric B) :
    optUnrestrictedArea B 2 = B.b * B.c := by
  unfold optUnrestrictedArea
  apply le_antisymm
  · refine csInf_le ⟨0, by rintro s ⟨P, rfl⟩; exact P.cutArea_nonneg⟩ ?_
    refine ⟨flatBisectionCut.toUnrestricted B (by decide), ?_⟩
    exact (flatBisectionCut_area B).symm
  · refine le_csInf ⟨B.b * B.c, flatBisectionCut.toUnrestricted B (by decide),
      (flatBisectionCut_area B).symm⟩ ?_
    rintro s ⟨P, rfl⟩
    exact hBox hcb hba P

/-! ### 4. 2D Honeycomb Constant & 3D Kelvin / Weaire–Phelan Asymptotic Framework -/

/-- The 2D hexagonal honeycomb cut-length constant `√(2√3) ≈ 1.8612` strictly beats the
    square-grid constant `2` (a 6.94% asymptotic reduction). -/
theorem hex_const_lt_square_const : Real.sqrt (2 * Real.sqrt 3) < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have h3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/--
**2D Honeycomb Theorem (Hales, 1999)** — stated cleanly as a proposition:
In the thin-slab 2D limit (`c` fixed, `n → ∞`), the asymptotic internal cut area per
unit-area piece is minimized by regular hexagons with constant `√(2√3) ≈ 1.8612 < 2`.
-/
def HoneycombTheorem2D (B : ButterBox) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ P : UnrestrictedPartition B n,
    (Real.sqrt (2 * Real.sqrt 3) - ε) * B.c * Real.sqrt (B.a * B.b * (n : ℝ)) ≤ P.cutArea

/--
**3D Kelvin / Weaire–Phelan Asymptotic Optimality Conjecture (Open Problem)**:
Let `c_WP ≈ 2.644` denote half the dimensionless surface area of a unit-volume cell in the
Weaire–Phelan (1993) curved foam structure (`c_WP < 2.653 = c_Kelvin < 2.657 = c_TruncOct < 3`).
Whether `c_WP` is the exact asymptotic infimum over all equal-volume 3D partitions remains open.
-/
def WeairePhelanConjecture3D (c_WP : ℝ) : Prop :=
  c_WP < 2.65 ∧
    ∀ (B : ButterBox) (ε : ℝ), ε > 0 → ∃ N : ℕ, ∀ n ≥ N, ∀ P : UnrestrictedPartition B n,
      (c_WP - ε) * (B.volume ^ ((2 : ℝ) / 3)) * ((n : ℝ) ^ ((1 : ℝ) / 3)) - B.halfOuterArea ≤
        P.cutArea

end ButterCuts
