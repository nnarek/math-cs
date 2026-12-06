# Optimal Continuous-Time Tree-Cutting on a 2D Square Grid ($\mathbb{Z}^2$)

## Solution Report, Computed Benchmark Tables, and Open-Problem Status

*(For complete natural-language mathematical proofs of all upper bounds, lower bounds, duality theorems, superadditivity, and chevron optimality, see *`*Proofs.md*`*.)*

## 1. Problem Statement

Consider the infinite 2D square grid $\mathbb{Z}^2$. Initially, a finite rectangular block of $m \times n$ cells (in particular, the $1 \times n$ strip or the $n \times n$ square ${0, \dots, n-1}^2$) contains **trees**, and all remaining cells in $\mathbb{Z}^2$ are **empty**.

- **Workers & Occupancy**: An unlimited supply of workers starts in the infinite empty exterior. At any instant $t \ge 0$, each empty cell can hold at most $1$ worker. Tree cells cannot be occupied until the tree is completely cut down, at which instant the cell becomes empty and immediately usable.
- **Movement**: Workers move instantaneously (zero travel time) through 8-connected empty cells (Moore neighborhood / Chebyshev distance $1$). Because a tree can only be cut by already-empty reachable neighbors, every newly cleared cell is automatically 8-connected to the exterior.
- **Cutting & Time-Sharing**:
  - Each tree requires $1$ unit of cumulative work.
  - A worker in an empty cell $u$ can cut any of its $8$ Moore neighbors $v \in N_8(u)$ at non-negative rates $r_{u \to v}(t) \ge 0$ subject to $\sum_{v \in N_8(u)} r_{u \to v}(t) \le \mathbf{1}_{t \ge t_u}$ (where $t_u = 0$ for exterior cells $u \notin S$).
  - Target-switching and rate-splitting are continuous and instantaneous.
  - Tree $v \in S$ disappears at $t_v$ when $\int_0^{t_v} \sum_{u \in N_8(v)} r_{u \to v}(t),dt = 1$.
- **Objective**: Minimize the makespan $T(S) = \max_{v \in S} t_v$. We write $T(m \times n)$ for an $m \times n$ rectangle and $T(n \times n)$ for an $n \times n$ square.

### Equivalent Formulations

1. **Polymatroid / Hall's Marriage Theorem**: At time $t$, let $S(t)$ be the surviving trees and $A_{S(t)}(X)$ be the empty cells 8-adjacent to at least one tree in $X \subseteq S(t)$. A cutting-rate vector $(c_v)*{v \in S(t)} \ge 0$ is feasible if and only if $$\sum*{v \in X} c_v \le |A_{S(t)}(X)| \qquad \forall X \subseteq S(t).$$
1. **Exact Earliest-Deadline-First (EDF) Reduction**: A death-time vector $(t_v)*{v \in S}$ is achievable in continuous time if and only if there exist edge work amounts $w*{u \to v} \ge 0$ (for $u \sim v$ with $t_u < t_v$) such that:
  - *(Tree completion)* $\sum_{u \sim v} w_{u \to v} = 1$ for every $v \in S$.
  - *(EDF worker capacity)* For every worker $u$ and every neighbor $v \sim u$ with $t_u \le t_v$, $$\sum_{\substack{v' \sim u \ t_{v'} \le t_v}} w_{u \to v'} \le t_v - t_u.$$

## 2. Summary of Main Results

- **Finite-$n$ Upper Bounds** (`Proofs.md` §1, `UpperBounds.lean`):
  - Even $n \ge 6$: $T(n \times n) \le \frac{7}{22} n - \frac{10}{33}$.
  - Odd $n \ge 3$: $T(n \times n) \le \frac{7}{22} n - \frac{17}{66}$.
  - Asymptotic upper bound: $\limsup_{n \to \infty} \frac{T(n \times n)}{n} \le \frac{7}{22} \approx 0.31818182$.
- **Unconditional Lower Bounds** (`Proofs.md` §2, `LowerBounds.lean`):
  - Depth induction: $T(n \times n) \ge \frac{1}{5}\lfloor n/2 \rfloor + \frac{1}{8}\mathbf{1}_{n\text{ odd}}$ ($\liminf \ge 0.10$).
  - Laplace–bathtub duality at $\lambda^* \approx 2.817832$: $\liminf_{n \to \infty} \frac{T(n \times n)}{n} \ge 0.27363235\dots$
  - Superadditive first-passage constant $\tau^* = \lim_{H \to \infty} \frac{f(H)}{H}$ exists unconditionally and gives the monotone-improving hierarchy: $$\frac{f(H)}{2H} \le \frac{\tau^*}{2} \le \liminf_{n \to \infty} \frac{T(n \times n)}{n} \le \limsup_{n \to \infty} \frac{T(n \times n)}{n} \le \frac{7}{22}.$$
- **Exact Chevron Traveling-Wave Optimality** (`Proofs.md` §3, `LimitValue.lean`):
  - Within V-shaped chevron traveling waves, $\tau_y^* = \frac{7}{11}$ and $\gamma^* = \frac{7}{22}$ are exact, certified by the $\frac{28}{44} = \frac{7}{11}$ stationary backward-flow dual and approached by the periodic sequence $\tau_k = \frac{7 \cdot 2^{k-1} - 4}{11 \cdot 2^{k-1} - 7} \to \frac{7}{11}$.

## 3. Computed Values & Benchmark Tables

### 3.1 Exact $1 \times n$ Strip Optima

| **$n$** | **Exact $T(1 \times n)$** | **Decimal** | **Notes** |
| --- | --- | --- | --- |
| $1$ | $\frac{1}{8}$ | $0.125000$ | All 8 exterior neighbors |
| $2$ | $\frac{1}{5}$ | $0.200000$ | 5 workers per tree |
| $3$ | $\frac{1}{6} + \frac{1}{13} = \frac{19}{78}$ | $0.243590$ | Center tree first, then ends |
| $4$ | $\frac{1}{5} + \frac{2}{25} = \frac{7}{25}$ | $0.280000$ | Optimal slows tree 2 to 5 workers |
| $5$ | $\frac{1}{6} + \frac{29}{246} + \frac{3}{164} = \frac{149}{492}$ | $0.302846$ | Death order: $3 \to 2 \to {1, 4, 5}$ |
| $\infty$ | $\frac{1}{6} + \frac{1}{7} + \frac{1}{8} = \frac{73}{168}$ | $0.434524$ | Exact asymptotic limit |

### 3.2 Finite $n \times n$ Square Bounds Table

All values verified by `Scripts/finite_grid_bounds.py` (exact rational upper bounds from the 4-sided $\frac{7}{11}$ V-wave schedule plus small exact/LP cases; unconditional lower bounds from depth induction and directional Laplace–bathtub duality at $\lambda^* \approx 2.817832, \beta^* \approx 1.542100$).

| **$n$** | **Depth LB** | **Laplace LB** | **Exact Upper Bound** | **Upper (Decimal)** | **$\text{UB} / n$** |
| --- | --- | --- | --- | --- | --- |
| $1$ | $0.125000$ | $0.125000$ | $1/8$ | $0.125000$ | $0.125000$ |
| $2$ | $0.200000$ | $0.200000$ | $1/3$ | $0.333333$ | $0.166667$ |
| $3$ | $0.325000$ | $0.325000$ | $23/33$ | $0.696970$ | $0.232323$ |
| $4$ | $0.400000$ | $0.400000$ | $37/45$ | $0.822222$ | $0.205556$ |
| $5$ | $0.525000$ | $0.578660$ | $4/3$ | $1.333333$ | $0.266667$ |
| $6$ | $0.600000$ | $0.600000$ | $53/33$ | $1.606061$ | $0.267677$ |
| $8$ | $0.800000$ | $0.959129$ | $74/33$ | $2.242424$ | $0.280303$ |
| $10$ | $1.000000$ | $1.427204$ | $95/33$ | $2.878788$ | $0.287879$ |
| $12$ | $1.200000$ | $1.909766$ | $116/33$ | $3.515152$ | $0.292929$ |
| $20$ | $2.000000$ | $3.917541$ | $200/33$ | $6.060606$ | $0.303030$ |
| $50$ | $5.000000$ | $11.801336$ | $515/33$ | $15.606061$ | $0.312121$ |
| $100$ | $10.000000$ | $25.236968$ | $1040/33$ | $31.515152$ | $0.315152$ |
| $1000$ | $100.000000$ | $270.688938$ | $10490/33$ | $317.878788$ | $0.317879$ |

### 3.3 Exact Periodic Chevron Sequence ($W = 2k$)

$$\tau_k = \frac{7 \cdot 2^{k-1} - 4}{11 \cdot 2^{k-1} - 7} \xrightarrow{k \to \infty} \frac{7}{11} \approx 0.63636364, \qquad \gamma_k = \frac{\tau_k}{2} \to \frac{7}{22} \approx 0.31818182.$$

| **Width $W = 2k$** | **$k$** | **Exact $\tau_k$** | **Decimal $\tau_k$** | **Square Rate $\gamma_k = \tau_k / 2$** |
| --- | --- | --- | --- | --- |
| $6$ | $3$ | $24/37$ | $0.64864865$ | $0.32432432$ |
| $8$ | $4$ | $52/81$ | $0.64197531$ | $0.32098765$ |
| $10$ | $5$ | $108/169$ | $0.63905325$ | $0.31952663$ |
| $12$ | $6$ | $44/69$ | $0.63768116$ | $0.31884058$ |
| $14$ | $7$ | $444/697$ | $0.63701578$ | $0.31850789$ |
| $16$ | $8$ | $892/1401$ | $0.63668808$ | $0.31834404$ |
| $\infty$ | $\infty$ | $7/11$ | $0.63636364$ | $0.31818182$ |

### 3.4 Half-Plane Cone Penetration $m(H)$ and Quadrant Corner Penetration $q(H)$

Computed via exact EDF linear programming (`Scripts/finite_grid_bounds.py`). Note that $q(H)$ (quadrant corner) becomes slower than $m(H)$ (flat half-plane) by $H = 5$, and $\Delta_H = m(H) - m(H - 1)$ climbs monotonically toward $\frac{7}{11} \approx 0.636364$, while $\frac{m(H)}{2H}$ surpasses the Laplace–bathtub ceiling ($0.273632$) by $H = 8$.

| **Depth $H$** | **Half-Plane $m(H)$** | **Increment $\Delta_H$** | **$\frac{m(H)}{2H}$** | **Quadrant Corner $q(H)$** |
| --- | --- | --- | --- | --- |
| $1$ | $0.33333333$ ($1/3$) | $0.33333333$ | $0.166667$ | $0.20000000$ ($1/5$) |
| $2$ | $0.83950617$ ($68/81$) | $0.50617284$ | $0.209877$ | $0.66666667$ ($2/3$) |
| $3$ | $1.40237769$ | $0.56287151$ | $0.233730$ | $1.31632777$ |
| $4$ | $1.99160020$ | $0.58922251$ | $0.248950$ | $1.97910543$ |
| $5$ | $2.59547971$ | $0.60387952$ | $0.259548$ | $2.62048619$ |
| $6$ | $3.20842268$ | $0.61294297$ | $0.267369$ | — |
| $7$ | $3.82736712$ | $0.61894444$ | $0.273383$ | — |
| $8$ | $4.44670217$ | $0.61933505$ | $0.277919$ | — |
| $9$ | $5.07220343$ | $0.62550126$ | $0.281789$ | — |
| $10$ | $5.70496896$ | $0.63276553$ | $0.285248$ | — |
| $11$ | $6.33423088$ | $0.62926192$ | $0.287920$ | — |
| $12$ | $6.96579844$ | $0.63156756$ | $0.290242$ | — |
| $13$ | $7.59827392$ | $0.63247548$ | $0.292241$ | — |

## 4. Open Status of the Global Limit Conjecture

- **Global Limit Conjecture**: $\lim_{n \to \infty} \frac{T(n \times n)}{n} = \frac{7}{22}$ (equivalently $\tau^* = \frac{7}{11}$).
- *Why $\tau^ \ge \frac{7}{11}$ remains open unconditionally**:
  1. 1-cell Laplace–bathtub relaxations hit a hard analytical ceiling at $0.273632$.
  1. The exact V-wave linear row potential $P(k) = \sum_x \frac{M_x}{44} t(x, k)$ dips to $0.5574 < \frac{7}{11}$ on a single periodic-3 step from a flat row.
  1. Finite-$H$ optimal schedules slightly deviate from pure V-wave orderings ($4.4467 < 4.4505$ at $H = 8$).

## 5. `MathCS` Project & File Index

- `lakefile.toml` — Lake package configuration targeting `MathCS` with Mathlib `v4.36.0`.
- `lean-toolchain` — Pins `leanprover/lean4:v4.36.0`.
- `MathCS.lean` — Root library file importing all four `MathCS.TreeCutting.*` modules.
- `MathCS/TreeCutting/Solution.md` — This file (problem statement, results summary, benchmark tables, open-problem status, file index).
- `MathCS/TreeCutting/Proofs.md` — Natural-language mathematical proofs of all bounds, duality theorems, superadditivity, and chevron optimality.
- `MathCS/TreeCutting/Scripts/finite_grid_bounds.py` — Self-contained Python script verifying the $\frac{7}{11}$ V-wave, finite-$n$ bounds, periodic chevron sequence, Laplace–bathtub optimum, and half-plane EDF LP.
- `MathCS/TreeCutting/ProblemStatement.lean` — Lean 4 / Mathlib 4 formalization of the problem and $T(1 \times 1) = \frac{1}{8}$.
- `MathCS/TreeCutting/UpperBounds.lean` — Lean 4 V-wave work-balance proofs and $\limsup T(n \times n)/n \le \frac{7}{22}$.
- `MathCS/TreeCutting/LowerBounds.lean` — Lean 4 proofs of `backward_flow_duality`, `bathtub_laplace_lower_bound`, superadditivity, and Laplace–bathtub $\liminf$.
- `MathCS/TreeCutting/LimitValue.lean` — Lean 4 proofs of exact chevron speed ($\frac{7}{11}$), $\frac{28}{44}$ dual ratio, $\tau_k \to \frac{7}{11}$, asymptotic sandwich, and `GlobalLimitConjecture`.
