# Natural-Language Proofs: Optimal Equal-Volume Butter Cutting (`MathCS.ButterCuts`)

This document provides the complete natural-language mathematical proofs accompanying the Lean 4 formalization in `MathCS/MathCS/ButterCuts/` (`ProblemStatement.lean`, `LinearCuts.lean`, `CurvedCuts.lean`, and `Examples.lean`).

## 1. Problem Statement and Formal Model

Let $B(a, b, c) = [0, a] \times [0, b] \times [0, c] \subset \mathbb{R}^3$ be a rectangular block of butter with positive side lengths $a \ge b \ge c > 0$, total volume $V = abc$, and exterior surface area $A_{\text{ext}} = 2(ab + bc + ca)$.

Given an integer $n \ge 1$, we wish to partition $B(a, b, c)$ into $n$ measurable (finite-perimeter / Caccioppoli) pieces $P_1, \dots, P_n$ of equal volume $v = \frac{abc}{n}$ so as to minimize the total newly exposed (bacteria-susceptible) surface area.

Because every interior cut surface $\Sigma$ of 2-dimensional Hausdorff measure $S = \mathcal{H}^2(\Sigma)$ creates two newly exposed faces (one on each adjacent piece), while the exterior boundary $\partial B$ is counted once, surface-area conservation gives: $$\sum_{i=1}^{n} \mathcal{H}^2(\partial P_i) = 2(ab + bc + ca) + 2S.$$ Hence minimizing total exposed cut surface area ($2S$), total internal interface area ($S$), and the sum of piece surface areas ($\sum \mathcal{H}^2(\partial P_i)$) are all strictly equivalent.

## 2. Optimal Linear (Straight-Line) Cuts

### Theorem 2.1 (Exact AM–GM Lower Bound for Axis-Aligned Grid Cuts)

For any axis-aligned grid partition into $k_1 \times k_2 \times k_3 = n$ congruent rectangular sub-blocks ($k_1, k_2, k_3 \in \mathbb{N}*+$), the total internal cut area is $$S*{\text{grid}}(k_1, k_2, k_3) = (k_1 - 1)bc + (k_2 - 1)ac + (k_3 - 1)ab = V\left(\frac{k_1}{a} + \frac{k_2}{b} + \frac{k_3}{c}\right) - (ab + bc + ca),$$ and satisfies the universal lower bound $$S_{\text{grid}}(k_1, k_2, k_3) \ge 3,V^{2/3} n^{1/3} - (ab + bc + ca).$$ Equality holds if and only if $\frac{a}{k_1} = \frac{b}{k_2} = \frac{c}{k_3} = v^{1/3}$, i.e., every sub-block is an exact cube.

**Proof.** Applying the 3-term AM–GM inequality to the positive reals $\frac{k_1}{a}, \frac{k_2}{b}, \frac{k_3}{c}$ gives: $$\frac{1}{3}\left(\frac{k_1}{a} + \frac{k_2}{b} + \frac{k_3}{c}\right) \ge \left(\frac{k_1 k_2 k_3}{abc}\right)^{1/3} = \left(\frac{n}{V}\right)^{1/3}.$$ Multiplying by $3V$ and subtracting $ab + bc + ca$ yields $S_{\text{grid}} \ge 3V^{2/3} n^{1/3} - (ab + bc + ca)$, with equality iff $\frac{k_1}{a} = \frac{k_2}{b} = \frac{k_3}{c}$. $\blacksquare$

### Theorem 2.2 (Exact Discrete Optimality of `bestGridCut`)

Let $D_3(n) = {(k_1, k_2, k_3) \in \mathbb{N}*+^3 : k_1 k_2 k_3 = n}$. The algorithm *`*bestGridCut(a, b, c, n)*`* enumerates all triples in $D_3(n)$ (via $k_1 \mid n$, $k_2 \mid (n/k_1)$, $k_3 = n / (k_1 k_2)$) and returns a minimizer of $S*{\text{grid}}$. Because $D_3(n)$ is finite and non-empty (containing $(n, 1, 1)$), `bestGridCut` is unconditionally globally optimal among all axis-aligned straight-line grid cuts for every $(a, b, c)$ and every $n \ge 1$.

*(Formalized in *`*LinearCuts.lean*`* as *`*gridCutArea_ge_amgm*`*, *`*gridCutArea_eq_amgm_of_cubes*`*, and *`*bestGridCut_optimal*`*.)*

## 3. Unrestricted (Curved) Continuous Cuts

### Theorem 3.1 (Universal 3D Isoperimetric Lower Bound)

By the classical 3D Isoperimetric Inequality (De Giorgi / Federer–Fleming), every finite-perimeter region $P_i \subset \mathbb{R}^3$ of volume $v = V/n$ has surface area at least that of a ball of volume $v$: $$\mathcal{H}^2(\partial P_i) \ge (36\pi)^{1/3} v^{2/3}.$$ Summing over $i = 1, \dots, n$ and applying surface-area conservation $\sum \mathcal{H}^2(\partial P_i) = 2(ab + bc + ca) + 2S$ yields, for **every** possible partition (straight or curved): $$S \ge \left(\frac{9\pi}{2}\right)^{1/3} V^{2/3} n^{1/3} - (ab + bc + ca) \approx 2.4180,V^{2/3} n^{1/3} - (ab + bc + ca).$$

### Theorem 3.2 (Unconditional Proof That Curved Cuts Beat Straight Cuts in 3D: Corner Octant)

Cutting a single piece of volume $v$ from a corner of $B(a, b, c)$:

- A flat corner cube has side $v^{1/3}$ and internal cut area $S_{\text{cube}} = 3,v^{2/3}$.
- A curved eighth-sphere of radius $r = \left(\frac{6v}{\pi}\right)^{1/3}$ meets all three butter walls at $90^\circ$ and has internal cut area: $$S_{\text{octant}} = \frac{1}{8}(4\pi r^2) = \left(\frac{9\pi}{2}\right)^{1/3} v^{2/3} \approx 2.4180,v^{2/3} < 3,v^{2/3},$$ a **19.40%** reduction (`corner_octant_beats_cube` in `CurvedCuts.lean`).

### Theorem 3.3 (Necessary Conditions for Global Optimality: Plateau's Laws)

By Almgren's regularity theory and Taylor's classification of minimal cones (1976), any globally area-minimizing equal-volume partition of $B(a, b, c)$ must satisfy **Plateau's laws**:

1. Every smooth cut sheet has **constant mean curvature** (portions of planes, spheres, or CMC minimal surfaces).
1. Internal sheets meet the outer boundary $\partial B$ orthogonally at **$90^\circ$**.
1. Three sheets meet along smooth curves at **$120^\circ$**, and four curves meet at interior vertices at the tetrahedral angle $\arccos(-1/3) \approx 109.47^\circ$.

Because any straight-line grid has $90^\circ$ internal intersections, it violates Plateau's laws and can always be strictly shortened for $n \ge 3$.

### Theorem 3.4 (Exact $n = 2$ Global Optimality and Large-$n$ Asymptotics)

- **$n = 2$ (Bokowski–Sperner 1979 / Relative Isoperimetric Theorem for Boxes):** When $a \ge b \ge c$, the single flat plane perpendicular to the longest edge $a$ achieves $S = bc$, which is globally optimal across ALL straight and curved cuts (`n2_flat_cut_globally_optimal`).
- **2D Thin-Slab Limit ($n \to \infty$, Hales's Honeycomb Theorem, 1999):** Regular hexagons minimize bulk cut length per unit-area piece at $\sqrt{2\sqrt{3}},c\sqrt{abn} \approx 1.8612,c\sqrt{abn}$ vs. $2c\sqrt{abn}$ for a square grid (**6.94%** reduction).
- **3D Bulk Limit ($n \to \infty$, Kelvin / Weaire–Phelan Conjecture):**
  - Cubic Grid (axis-aligned linear): $3.000,V^{2/3} n^{1/3}$
  - Flat Truncated Octahedra (tilted planar): $2.657,V^{2/3} n^{1/3}$ ($-11.4%$)
  - Curved Kelvin Foam (1887): $2.653,V^{2/3} n^{1/3}$ ($-11.6%$)
  - Curved Weaire–Phelan Foam (1993, best known): $2.644,V^{2/3} n^{1/3}$ ($-11.9%$)
  - Unattainable Sphere-Pack Lower Bound: $2.418,V^{2/3} n^{1/3}$.

*(Whether Weaire–Phelan is the exact asymptotic global minimum in 3D remains a famous open problem in geometric measure theory, cleanly isolated in *`*CurvedCuts.lean*`* as *`*WeairePhelanConjecture3D*`*.)*

## 4. Worked Proofs for the $1 \times 2 \times 4$ Butter Block (`Examples.lean`)

Let $a = 4, b = 2, c = 1$, so $V = 8$ and $ab + bc + ca = 14$.

### 4.1 $n = 2$ ($v = 4$)

- `bestGridCut(4, 2, 1, 2) = (2, 1, 1)` gives $S = bc = 2$.
- By Theorem 3.4, $S = 2$ is globally optimal over both linear and curved cuts.

### 4.2 $n = 4$ ($v = 2$)

- **Best axis-aligned linear grid:** Both $(4, 1, 1)$ and $(2, 2, 1)$ give $S_{\text{grid}} = 6$.
- **Best non-grid straight double-Y:** Place a horizontal central segment from $(2-d, 1)$ to $(2+d, 1)$ and connect its endpoints to $(d, 0), (d, 2), (4-d, 0), (4-d, 2)$. The left trapezoid has area $2 \cdot \frac{d + (2-d)}{2} = 2$ identically! Minimizing $L(d) = 2d + 4\sqrt{(2-2d)^2 + 1}$ gives $2 - 2d = \frac{1}{\sqrt{15}}$ and $$S_{\text{straight-Y}} = 2 + \sqrt{15} \approx 5.872983 < 6.$$
- **Optimal curved Plateau double-Y:** Replace the four diagonal arms with circular arcs of radius $R = 2$ spanning $\phi = \frac{\pi}{6}$ ($30^\circ$), centered on $y = 0$ and $y = 2$. Each arc hits the butter wall at **exact $90^\circ$** and meets the horizontal segment at **exact $120^\circ$**. Setting the left piece area equal to $2$ gives $d = 1 + \frac{\sqrt{3}}{2} - \frac{\pi}{3} \approx 0.818828$, and total cut area: $$S_{\text{curved}} = 2d + 4\left(R \cdot \frac{\pi}{6}\right) = 2 + \sqrt{3} + \frac{2\pi}{3} \approx 5.826446 < 5.872983 < 6,$$ a **2.89%** reduction over the optimal linear grid (proved unconditionally in `Examples.lean`).

### 4.3 $n = 8$ ($v = 1$)

- **Best axis-aligned linear grid:** $(4, 2, 1)$ divides the block into eight exact $1 \times 1 \times 1$ unit cubes, hitting **exact AM–GM equality**: $$S_{\text{grid}} = 3 \cdot 8^{2/3} \cdot 8^{1/3} - 14 = 24 - 14 = 10.$$
- **Curved Plateau twin diagonal double-Y:** Split at $x = 2$ (area $2$) into two $2 \times 2 \times 1$ halves. In each $2 \times 2$ square, place a diagonal central segment from $(s, s)$ to $(2-s, 2-s)$ and four circular arcs of central angle $\phi = \frac{\pi}{12}$ ($15^\circ$) and radius $R = \frac{s}{\sin(\pi/12)}$, meeting the square's boundaries at **$90^\circ$** and the central segment at **$120^\circ$**. Area conservation requires $s = \left(1 - \cot\frac{\pi}{12} + \frac{\pi/12}{\sin^2(\pi/12)}\right)^{-1/2} \approx 0.922083$, giving $L_{2\times 2} \approx 3.951186 < 4$ and total cut area: $$S_{\text{curved}} = 2 + 2 L_{2\times 2} \approx 9.902372 < 10.$$ This proves constructively that **even when straight-line cuts achieve exact AM–GM cube equality, curved soap-film cuts strictly beat them**.

### 4.4 $n = 64$ ($v = 1/8$)

- **Best axis-aligned linear grid:** $(8, 4, 2)$ yields 64 exact $\frac{1}{2} \times \frac{1}{2} \times \frac{1}{2}$ cubes, hitting exact 3D AM–GM equality $S_{\text{grid}} = 3 \cdot 4 \cdot 4 - 14 = 34$.
- **Curved 3D foam:** Weaire–Phelan scaling drops the bulk area by ~11.9%.
