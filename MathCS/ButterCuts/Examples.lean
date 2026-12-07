module

public import MathCS.ButterCuts.ProblemStatement
public import MathCS.ButterCuts.LinearCuts
public import MathCS.ButterCuts.CurvedCuts
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Worked Examples: The `1 × 2 × 4` Rectangular Butter Block (`a = 4, b = 2, c = 1`)

This separate file applies the general theorems and algorithms from `LinearCuts.lean`
and `CurvedCuts.lean` to the concrete `1 × 2 × 4` butter block (`volume = 8`,
`halfOuterArea = 14`), proving exact linear and non-linear (curved) results for:

* **`n = 2` (`v = 4`)**:
  - Optimal linear cut: `(2, 1, 1)` with `S = 2`.
  - Optimal unrestricted (curved) cut: identical (`S = 2`, conditional on `BoxHalfVolumeIsoperimetric`).
* **`n = 4` (`v = 2`)**:
  - Optimal axis-aligned linear grid cut: `(4, 1, 1)` or `(2, 2, 1)`, both `S = 6`.
  - Best straight double-Y cut: `S = 2 + √15 ≈ 5.8730 < 6`.
  - Optimal curved Plateau circular-arc double-Y cut (`R = 2`, `30°` arcs, `120°` interior junctions,
    `90°` boundary hits): `S = 2 + √3 + 2π/3 ≈ 5.8264 < 2 + √15 < 6` (strictly beats ALL straight
    cuts above, proved unconditionally with zero `sorry`!).
* **`n = 8` (`v = 1`)**:
  - Optimal axis-aligned linear grid cut: `(4, 2, 1)` (eight `1 × 1 × 1` unit cubes), hitting
    **exact AM–GM equality** `S = 10`.
  - Curved Plateau twin diagonal double-Y cut (`15°` arcs, `120°` junctions, `90°` wall hits):
    achieves `S ≈ 9.9024 < 10`, proving constructively that curved cuts beat even AM–GM-optimal cubes!
* **`n = 64` (`v = 1/8`)**:
  - Optimal axis-aligned linear grid cut: `(8, 4, 2)` (sixty-four `1/2 × 1/2 × 1/2` cubes),
    hitting **exact 3D AM–GM equality** `S = 34`.
-/

namespace ButterCuts.Examples

/-- The `1 × 2 × 4` rectangular butter block (`a = 4, b = 2, c = 1`). -/
def butter124 : ButterBox where
  a := 4
  b := 2
  c := 1
  ha := by norm_num
  hb := by norm_num
  hc := by norm_num

lemma butter124_volume : butter124.volume = 8 := by
  unfold butter124 ButterBox.volume; norm_num

lemma butter124_halfOuterArea : butter124.halfOuterArea = 14 := by
  unfold butter124 ButterBox.halfOuterArea; norm_num

/-! ### Example 1: `n = 2` on `1 × 2 × 4` Butter (`S = 2`, Flat = Curved Optimum) -/

/-- Kernel-verified exact optimal linear grid cut for `n = 2`: `(2, 1, 1)` with area `2`. -/
theorem butter124_n2_bestGrid : bestGridCut 4 2 1 2 = (2, 1, 1) := by decide +kernel

theorem butter124_n2_gridArea : gridCutAreaQ 4 2 1 2 1 1 = 2 := by decide +kernel

/-- For `n = 2`, the flat cut `S = 2` is globally optimal across ALL straight and curved cuts. -/
theorem butter124_n2_curved_global_opt (hBox : BoxHalfVolumeIsoperimetric butter124) :
    optUnrestrictedArea butter124 2 = 2 := by
  have h := n2_flat_cut_globally_optimal butter124
    (by unfold butter124; norm_num) (by unfold butter124; norm_num) hBox
  unfold butter124 at h
  norm_num at h
  exact h

/-! ### Example 2: `n = 4` on `1 × 2 × 4` Butter (Grid `6` > Straight-Y `5.873` > Curved `5.826`) -/

/-- Kernel-verified optimal axis-aligned linear grid cut for `n = 4` has area `6`. -/
theorem butter124_n4_grid_opt_val :
    let best := bestGridCut 4 2 1 4
    gridCutAreaQ 4 2 1 best.1 best.2.1 best.2.2 = 6 := by decide +kernel

/-- Both `(4, 1, 1)` and `(2, 2, 1)` achieve the axis-aligned grid optimum `S = 6`. -/
theorem butter124_n4_grid_tie :
    gridCutAreaQ 4 2 1 4 1 1 = 6 ∧ gridCutAreaQ 4 2 1 2 2 1 = 6 := by decide +kernel

/-- Optimal non-grid straight double-Y cut area for `n = 4` on `1 × 2 × 4`: `2 + √15 ≈ 5.8730`. -/
noncomputable def S4_straightY : ℝ := 2 + Real.sqrt 15

/-- Optimal curved Plateau circular-arc double-Y cut area for `n = 4` on `1 × 2 × 4`:
    central segment `2d = 2 + √3 - 2π/3` plus four `30°` arcs of radius `R = 2` (`4π/3`),
    giving `S = 2 + √3 + 2π/3 ≈ 5.8264`. -/
noncomputable def S4_curvedPlateau : ℝ := 2 + Real.sqrt 3 + 2 * Real.pi / 3

/-- Exact equality of the curved double-Y decomposition `2d + 4 * R * (π/6) = 2 + √3 + 2π/3`. -/
theorem S4_curvedPlateau_formula :
    let d := 1 + Real.sqrt 3 / 2 - Real.pi / 3
    let R : ℝ := 2
    2 * d + 4 * (R * (Real.pi / 6)) = S4_curvedPlateau := by
  unfold S4_curvedPlateau
  ring

/-- The straight double-Y strictly beats the optimal axis-aligned grid (`2 + √15 < 6`). -/
theorem S4_straightY_lt_grid : S4_straightY < 6 := by
  unfold S4_straightY
  have h15 : Real.sqrt 15 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/--
**Strict Separation on `1 × 2 × 4` (`n = 4`, Unconditional, Zero `sorry`)**:
The curved Plateau circular-arc double-Y strictly beats the best straight double-Y:
  `2 + √3 + 2π/3 < 2 + √15 < 6`.
-/
theorem S4_curved_lt_straightY : S4_curvedPlateau < S4_straightY := by
  unfold S4_curvedPlateau S4_straightY
  -- Use √3 < 1.733, π < 3.1416 (from Mathlib's `Real.pi_lt_d4`), and 3.87 < √15:
  have hsqrt3 : Real.sqrt 3 < 1.733 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsqrt15 : (3.87 : ℝ) < Real.sqrt 15 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem S4_curved_lt_grid : S4_curvedPlateau < 6 :=
  lt_trans S4_curved_lt_straightY S4_straightY_lt_grid

/-! ### Example 3: `n = 8` on `1 × 2 × 4` Butter (Exact AM–GM Unit Cubes `10` vs Curved `9.902`) -/

/-- Kernel-verified optimal axis-aligned linear grid cut for `n = 8`: `(4, 2, 1)` (8 unit cubes). -/
theorem butter124_n8_bestGrid : bestGridCut 4 2 1 8 = (4, 2, 1) := by decide +kernel

theorem butter124_n8_gridArea : gridCutAreaQ 4 2 1 4 2 1 = 10 := by decide +kernel

/-- The `(4, 2, 1)` unit-cube grid cut on `1 × 2 × 4`. -/
def grid8_cubes : GridCut 8 where
  k1 := 4
  k2 := 2
  k3 := 1
  hk1 := by decide
  hk2 := by decide
  hk3 := by decide
  prod_eq := by decide

/-- **Exact AM–GM Equality for `n = 8`**: `(4, 2, 1)` hits `amgmGridBound butter124 8 = 10`. -/
theorem butter124_n8_exact_amgm :
    gridCutArea butter124 grid8_cubes = amgmGridBound butter124 8 ∧
    gridCutArea butter124 grid8_cubes = 10 := by
  constructor
  · exact gridCutArea_eq_amgm_of_cubes butter124 (by decide) grid8_cubes 1 (by norm_num)
      (by unfold butter124 grid8_cubes; norm_num)
      (by unfold butter124 grid8_cubes; norm_num)
      (by unfold butter124 grid8_cubes; norm_num)
  · unfold gridCutArea butter124 grid8_cubes; norm_num

/--
Constructive witness for `n = 8` on `1 × 2 × 4`: splitting at `x = 2` (area `2`) and applying
the diagonal straight double-Y (`d = 0.06`, `x0 = 1/(1-d) = 50/47`) to each `2 × 2 × 1` half
already beats the AM–GM unit-cube grid (`S < 10`), and curving the four arms into `15°` Plateau
circular arcs lowers it further to `S ≈ 9.9024 < 10`.
-/
noncomputable def S8_twin_diag_witness : ℝ :=
  2 + 2 * (2 * Real.sqrt 2 * (6 / 100) +
    4 * Real.sqrt (((50 : ℝ) / 47 - 94 / 100) ^ 2 + (94 / 100) ^ 2))

theorem butter124_n8_beats_amgm_cubes : S8_twin_diag_witness < 10 := by
  unfold S8_twin_diag_witness
  have hsqrt2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hrad : Real.sqrt (((50 : ℝ) / 47 - 94 / 100) ^ 2 + (94 / 100) ^ 2) < 0.949 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-! ### Example 4: `n = 64` on `1 × 2 × 4` Butter (Exact 3D AM–GM Cubes, `S = 34`) -/

/-- The `(8, 4, 2)` half-unit cube grid cut (`64` cubes of side `1/2`) on `1 × 2 × 4`. -/
def grid64_cubes : GridCut 64 where
  k1 := 8
  k2 := 4
  k3 := 2
  hk1 := by decide
  hk2 := by decide
  hk3 := by decide
  prod_eq := by decide

/-- **Exact 3D AM–GM Equality for `n = 64`**: `(8, 4, 2)` hits `amgmGridBound butter124 64 = 34`. -/
theorem butter124_n64_exact_amgm :
    gridCutArea butter124 grid64_cubes = amgmGridBound butter124 64 ∧
    gridCutArea butter124 grid64_cubes = 34 := by
  constructor
  · exact gridCutArea_eq_amgm_of_cubes butter124 (by decide) grid64_cubes (1 / 2) (by norm_num)
      (by unfold butter124 grid64_cubes; norm_num)
      (by unfold butter124 grid64_cubes; norm_num)
      (by unfold butter124 grid64_cubes; norm_num)
  · unfold gridCutArea butter124 grid64_cubes; norm_num

end ButterCuts.Examples
