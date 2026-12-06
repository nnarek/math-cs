# N-Person 1D Discrete Finite Particle Search (`NPeople`)

## Overview

This module formalizes and solves the **$N$-person** 1D discrete finite particle-search problem for **any** $N \ge 1$ and **any** finite discrete probability distribution $D$ supported on $[a, b] \subset \mathbb{Z}$.

- All $N$ searchers start at cell `0` at time $t = 0$.
- Each searcher follows its own pre-agreed deterministic `ParityTraj` (unit steps $\pm 1$ while searching away from `0`, optional even pauses at `0`, ending at `0`).
- Searchers cannot communicate unless they occupy the same cell at the same time and cannot leave marks/hints in cells.
- **Stopping condition**: the game finishes when the particle has been discovered **and all $N$ searchers have returned to cell **`**0**` (with optimal speed-1 interception after discovery).
- **Objective**: minimize the expected completion time $\mathbb{E}[T(X \mid Y)]$.

## Main Results

1. **Grand Theorem A — Exact $N$-to-$2$ Envelope Reduction (**`**NToTwoReduction.lean**`**)**: For **every** $N \ge 2$, **every** distribution $D$, and **every** $N$-person strategy $Y = (y_1, \dots, y_N)$, the **clamped 2-agent envelope** $$L(t) = \min!\big(0, \min_i y_i(t)\big) \le 0, \qquad R(t) = \max!\big(0, \max_i y_i(t)\big) \ge 0$$ (with Agents $3, \dots, N$ staying at cell `0` forever) dominates $Y$ **pointwise at every cell $x$**: $$T(x \mid L, R, \mathbf{0}, \dots, \mathbf{0}) \le T(x \mid y_1, \dots, y_N).$$ Thus, on the 1D line, **2 searchers are already strictly sufficient**: adding a 3rd, 4th, or $N$-th searcher yields **zero** reduction in optimal expected return time.
1. **Grand Theorem B — Provably Globally Optimal Algorithm (**`**OptimalSolver.lean**`**)**: Combining Grand Theorem A with an explicit **Finite-Horizon Truncation Theorem** ($M = \lfloor U / p_{\min} \rfloor$, length $\le 2M$), `solveOptimalNPeople` is formally proved to be **unconditionally globally optimal** over all $N$-person `ParityTraj` strategies for every $N \ge 1$ and every finite discrete distribution $D$.
1. **Scalable Polynomial-Time Solver (**`**syncDPTableSolve**`**)**: For larger grids (such as Binomial `[-5, 5]` or `[-25, 25]`), `OptimalSolver.lean` also provides the $O(n_L^2 n_R^2)$ synchronized check-in DP embedded into $N$ agents via `embedTwo N`.

## File Structure

| **File** | **Contents** |
| --- | --- |
| `ProblemStatement.lean` | `DiscreteDist`, `ParityTraj`, 1-Lipschitzness, Discrete IVT, `firstVisitN`, `agentCompletion`, `completionTimeN`, `expectedReturnTimeN`, and `wireless_lower_bound` ($2,\mathbb{E}[ |
| `NToTwoReduction.lean` | Clamped envelope `(envLeft, envRight)`, `embedTwo`, exact parity lemma (`agentCompletion_even`), Midpoint Interception Lemma, and **Grand Theorem A** (`envelope_dominates_N_agents`). |
| `OptimalSolver.lean` | Horizon truncation (`truncToZero`), baselines, Markov cutoff (`horizonCutoff`), complete finite enumerators, `solveOptimalNPeople`, **Grand Theorem B** (`solveOptimalNPeople_isGloballyOptimal`), and fast `syncDPTableSolve`. |
| `Examples.lean` | Verified examples across $N = 2, 3, 4, 5$: uniform `[-1, 1]` ($4/3$), one-sided `[2, 4]` ($6$), asymmetric `[-1, 2]` ($3$ vs. $7/2$), and shifted $\mathrm{Binomial}(10, 1/2)$ on `[-5, 5]` ($955/256$). |
| `Proofs.md` | Full human-readable mathematical proofs of all main theorems. |

## Concrete Examples Summary

| **Distribution** | **$N$** | **Optimal Strategy (Agents $3..N$ idle at **`**0**`**)** | **$\mathbb{E}[T^*]$** | **Wireless Bound $2\mathbb{E}[\|X\|]$** |
| --- | --- | --- | --- | --- |
| Uniform on ${-1, 0, 1}$ | $\ge 2$ | $L = [-1, 1],; R = [1, -1]$ | $4/3$ | $4/3$ |
| One-sided ${2, 3, 4}$ ($1/4, 1/2, 1/4$) | $\ge 2$ | $L = [],; R = 0 \to 4 \to 0$ | $6$ | $6$ |
| Asymmetric ${-1, 1, 2}$ ($1/2, 1/4, 1/4$) | $\ge 2$ | $L = [-1, 1],; R = [1, -1, 1, 1, -1, -1]$ | $3$ | $5/2$ |
| Shifted $\mathrm{Binomial}(10, 1/2)$ on $[-5, 5]$ | $\ge 2$ | Sync rounds $[(1,1),(2,2),(3,3),(4,4),(5,5)]$ | $955/256 \approx 3.7305$ | $315/128 \approx 2.4609$ |
