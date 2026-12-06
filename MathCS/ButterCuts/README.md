# Optimal Equal-Volume Butter Cutting (`MathCS.ButterCuts`)

Formalization, exact optimality proofs, worked $1 \times 2 \times 4$ examples, and 2D/3D visualizations for the **Optimal Equal-Volume Rectangular Butter-Cutting Problem** in Lean 4 (v4.36.0, Mathlib v4.36.0, `autoImplicit = false`):

Given an $a \times b \times c$ rectangular block of butter, partition it into $n$ equal-volume pieces so that the total newly exposed cut surface area (equivalently, total internal cut interface area $S$) is minimized—comparing (1) **straight-line cuts** and (2) **unrestricted continuous curved cuts**.

For complete natural-language proofs, derivations, and Plateau-law analysis, see `Proofs.md`.

## Summary of Main Results

| **Result** | **Lean Theorem / Definition** | **Status** |
| --- | --- | --- |
| Formal box, grid cut, and unrestricted partition model | `ButterBox`, `GridCut`, `UnrestrictedPartition`, `optGridCutArea`, `optUnrestrictedArea` | Formalized (`ProblemStatement.lean`) |
| Exact continuous AM–GM lower bound for grid cuts ($3V^{2/3}n^{1/3} - (ab+bc+ca)$) | `gridCutArea_ge_amgm`, `gridCutArea_eq_amgm_of_cubes` | Proved unconditionally (zero `sorry`) |
| Exact computable linear grid-cut algorithm & global optimality | `bestGridCut`, `bestGridCut_optimal` | Proved unconditionally (zero `sorry`) |
| 3D curved corner eighth-sphere beats flat corner cube by 19.4% | `corner_octant_beats_cube` | Proved unconditionally (zero `sorry`) |
| Universal 3D isoperimetric lower bound over all curved partitions | `unrestricted_isoperimetric_lower_bound` | Proved conditional on `IsoperimetricInequality3D` |
| Exact $n = 2$ global optimality of flat cut ($S = bc$) | `n2_flat_cut_globally_optimal` | Proved conditional on `BoxHalfVolumeIsoperimetric` |
| 2D Honeycomb constant strictly beats square grid ($\sqrt{2\sqrt{3}} < 2$) | `hex_const_lt_square_const`, `HoneycombTheorem2D` | Constant proved unconditionally; Hales (1999) stated cleanly |
| 3D Kelvin / Weaire–Phelan asymptotic optimality ($\approx 2.644 < 3$) | `WeairePhelanConjecture3D` | Open problem (stated cleanly as proposition) |
| Worked $1 \times 2 \times 4$ butter examples ($n = 2, 4, 8, 64$) | `butter124_n2_*`, `S4_curved_lt_straightY`, `butter124_n8_beats_amgm_cubes`, `butter124_n64_exact_amgm` | Proved in `Examples.lean` |

## Featured Benchmark: $1 \times 2 \times 4$ Butter Block ($a = 4, b = 2, c = 1, V = 8$)

| **$n$** | **Piece Vol. $v$** | **Best Axis-Aligned Linear Grid** | **Best Non-Grid Straight Cut** | **Curved Plateau Cut** | **Curved Beats Linear?** |
| --- | --- | --- | --- | --- | --- |
| **$2$** | $4$ | $(2,1,1)$: **$S = 2.0000$** | $S = 2.0000$ | **$S = 2.0000$** (flat global opt.) | Tie (flat is optimal) |
| **$4$** | $2$ | $(4,1,1)$ or $(2,2,1)$: **$S = 6.0000$** | Double-Y: $2+\sqrt{15} \approx 5.8730$ | $30^\circ$ arcs: **$2+\sqrt{3}+\frac{2\pi}{3} \approx 5.8264$** | **Yes (−2.89% vs. grid)** |
| **$8$** | $1$ | $(4,2,1)$ unit cubes: **$S = 10.0000$** (AM–GM!) | Twin diag-Y: $9.9244$ | Twin $15^\circ$ arcs: **$S \approx 9.9024$** | **Yes (−0.98% vs. AM–GM cubes)** |
| **$64$** | $1/8$ | $(8,4,2)$ cubes: **$S = 34.0000$** (AM–GM!) | Trunc. oct. scaling | Weaire–Phelan 3D foam scaling | **Yes (up to −11.9% bulk)** |

## Directory Structure

`MathCS/MathCS/ButterCuts/`

├── ProblemStatement.lean     # ButterBox, GridCut, UnrestrictedPartition, surface conservation

├── LinearCuts.lean           # AM-GM lower bound, cube equality, exact bestGridCut algorithm & optimality

├── CurvedCuts.lean           # Corner eighth-sphere separation, 3D isoperimetric LB, n=2 optimality, Honeycomb & Weaire-Phelan

├── Examples.lean             # Separate file proving linear & curved solutions for 1 x 2 x 4 butter (n = 2, 4, 8, 64)

├── Proofs.md                 # Complete natural-language mathematical proofs

├── README.md                 # Project overview, summary tables, and build instructions

├── Scripts/

│   └── draw_butter_cuts.py   # Numerical verification & 2D/3D matplotlib figure generator

└── Figures/

├── butter_1x2x4_n4_comparison.png

├── butter_1x2x4_n8_comparison.png

└── butter_1x2x4_3d_and_scaling.png



## Building Locally & Regenerating Figures

1. Add the imports to `MathCS.lean`:

`import MathCS.ButterCuts.ProblemStatement`

```
import MathCS.ButterCuts.LinearCuts
import MathCS.ButterCuts.CurvedCuts
import MathCS.ButterCuts.Examples
```



1. From the `MathCS/` project root (Lean v4.36.0), run:

`lake build MathCS.ButterCuts`



1. To re-verify all numerical areas and regenerate the rendered figures:

`python3 MathCS/ButterCuts/Scripts/draw_butter_cuts.py MathCS/ButterCuts/Figures`



## References

- J. Bokowski and E. Sperner, *"Zerlegung konvexer Körper durch minimale Trennflächen"*, J. Reine Angew. Math. 311/312: 80–100 (1979).
- J. E. Taylor, *"The Structure of Singularities in Soap-Bubble-Like and Soap-Film-Like Minimal Surfaces"*, Annals of Mathematics 103(3): 489–539 (1976).
- T. C. Hales, *"The Honeycomb Conjecture"*, Discrete & Computational Geometry 25: 1–22 (2001, proved 1999).
- D. Weaire and R. Phelan, *"A Counter-Example to Kelvin's Conjecture on Minimal Surfaces"*, Philosophical Magazine Letters 69(2): 107–110 (1994).
