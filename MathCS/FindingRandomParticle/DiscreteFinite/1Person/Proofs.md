# Natural-Language Proofs: Finding a Random Particle on the Integer Line

This document contains the complete natural-language mathematical proofs accompanying the Lean 4 formalization in `MathCS/FindingRandomParticle/` (`ProblemStatement.lean`, `DynamicProgramming.lean`, `Optimality.lean`, and `Examples.lean`).

## 1. Problem Statement and Formal Model

Let $(a, b) \in \mathbb{Z} \times \mathbb{Z}$ with $a \le b$, and let $X$ be a random integer supported on the finite closed interval $[a, b] = {x \in \mathbb{Z} : a \le x \le b}$ with known discrete probability distribution $p : \mathbb{Z} \to \mathbb{Q}_{\ge 0}$ satisfying:

- $p(x) = 0$ for all $x < a$ or $x > b$,
- $\sum_{x=a}^{b} p(x) = 1$.

A searcher begins at the origin $0 \in \mathbb{Z}$ at time $t = 0$. The searcher can only see whether the particle is in its current cell; to inspect any other cell, it must move along $\mathbb{Z}$ in unit steps $s_t \in {-1, +1}$, each taking $1$ unit of time.

For any finite walk $w = (s_1, \dots, s_m) \in {-1, +1}^m$ starting at $0$, let $\mathrm{pos}_0 = 0$ and $\mathrm{pos}*t = \sum*{j=1}^t s_j$. The walk **covers** $[a, b]$ if every $x \in [a, b]$ appears among ${\mathrm{pos}_0, \dots, \mathrm{pos}_m}$. The **first discovery time** of cell $x$ is $$T_w(x) = \min { t \ge 0 : \mathrm{pos}*t = x },$$ with $T_w(0) = 0$. The ****expected discovery time**** of $w$ is $$\mathbb{E}[T_w] = \sum*{x=a}^{b} p(x) , T_w(x).$$

Let $L = \min(a, 0)$ and $R = \max(b, 0)$, so $[L, R]$ is the smallest closed integer interval containing both $0$ and $[a, b]$.

## 2. Backward Dynamic Programming Formulation

### 2.1 Unsearched Probability Mass & Step-Cost Decomposition

Because the searcher starts at $0$ and moves in unit steps $\pm 1$, at any time $t$ the set of already-inspected cells is a contiguous interval $[l, r]$ containing $0$. Define the **unsearched probability mass** outside $[l, r]$: $$Q(l, r) := \sum_{\substack{x \in [a, b] \ x < l \text{ or } x > r}} p(x).$$

By linearity of expectation, every single unit step taken while $[l, r]$ is the set of already-inspected cells increases $T_w(x)$ by $1$ for every unsearched $x \notin [l, r]$, and by $0$ for every already-inspected $x \in [l, r]$. Therefore, taking $d$ steps without discovering a new cell adds exactly $d \cdot Q(l, r)$ to the unconditional expected discovery time $\mathbb{E}[T_w]$.

Working with the **unconditional** remaining expected cost avoids dividing by $Q(l, r)$ and remains well-defined even when $Q(l, r) = 0$.

### 2.2 Bellman Recurrence

For $L \le l \le r \le R$ and $\mathrm{side} \in {\mathrm{left}, \mathrm{right}}$ (indicating whether the searcher is at $\mathrm{pos} = l$ or $\mathrm{pos} = r$), define $V(l, r, \mathrm{side})$ backward by the number of remaining unvisited cells $k = (l - L) + (R - r)$:

1. **Both boundaries reached ($l = L$ and $r = R$, i.e. $k = 0$)**: $$V(L, R, \mathrm{left}) = V(L, R, \mathrm{right}) = 0.$$
1. **Left boundary reached ($l = L$ and $r < R$)**: No further turning is needed; the searcher must sweep right to $r + 1$: $$V(L, r, \mathrm{side}) = (r + 1 - \mathrm{pos}) \cdot Q(L, r) + V(L, r + 1, \mathrm{right}).$$
1. **Right boundary reached ($L < l$ and $r = R$)**: Symmetrically, the searcher sweeps left to $l - 1$: $$V(l, R, \mathrm{side}) = (\mathrm{pos} - (l - 1)) \cdot Q(l, R) + V(l - 1, R, \mathrm{left}).$$
1. **Interior state ($L < l$ and $r < R$)**: The searcher either expands left to $l - 1$ or expands right to $r + 1$: $$V(l, r, \mathrm{side}) = \min\Big( (\mathrm{pos} - (l - 1)) \cdot Q(l, r) + V(l - 1, r, \mathrm{left}), ;; (r + 1 - \mathrm{pos}) \cdot Q(l, r) + V(l, r + 1, \mathrm{right}) \Big).$$

The optimal expected discovery time starting from $0$ is $V^* = V(0, 0, \mathrm{right}) = V(0, 0, \mathrm{left})$.

## 3. Proof of Exact Global Optimality & Zigzag Structure

### Lemma 3.1 (Endpoint Triangle Inequality)

For all $L \le l \le r \le R$: $$V(l, r, \mathrm{right}) \le (r - l) , Q(l, r) + V(l, r, \mathrm{left}), \qquad V(l, r, \mathrm{left}) \le (r - l) , Q(l, r) + V(l, r, \mathrm{right}).$$

**Proof.** We check directly by cases on the Bellman equation (no induction required).

- If $l = L$ and $r = R$, both sides are $0$.
- If $l = L$ and $r < R$, then $V(L, r, \mathrm{right}) = Q(L, r) + V(L, r+1, \mathrm{right})$ and $V(L, r, \mathrm{left}) = (r - L + 1) , Q(L, r) + V(L, r+1, \mathrm{right}) = (r - L) , Q(L, r) + V(L, r, \mathrm{right})$. Since $r - L \ge 0$ and $Q(L, r) \ge 0$, both inequalities hold immediately.
- The case $L < l$ and $r = R$ is symmetric.
- If $L < l$ and $r < R$, let $A = V(l-1, r, \mathrm{left})$ and $B = V(l, r+1, \mathrm{right})$. Then:
  - $V(l, r, \mathrm{right}) = \min((r - l + 1) Q + A, ; Q + B)$,
  - $V(l, r, \mathrm{left}) = \min(Q + A, ; (r - l + 1) Q + B)$. Adding $(r - l) Q$ to both branches of $V(l, r, \mathrm{left})$ gives $(r - l + 1) Q + A \ge V(l, r, \mathrm{right})$ and $(2(r - l) + 1) Q + B \ge Q + B \ge V(l, r, \mathrm{right})$. Thus $V(l, r, \mathrm{right}) \le (r - l) Q + V(l, r, \mathrm{left})$, and symmetrically for $V(l, r, \mathrm{left})$. $\blacksquare$

### Theorem 3.2 (Universal Bellman Lower Bound)

For **every** covering walk $w \in {-1, +1}^m$ starting at $0$ (including walks that turn around in the interior of already-searched cells or wander outside $[a, b]$), $$V(0, 0, \mathrm{right}) \le \mathbb{E}[T_w].$$

**Proof.** Define the potential function for any $L \le l \le r \le R$ and any $\mathrm{pos} \in \mathbb{Z}$: $$\Phi(l, r, \mathrm{pos}) := \min\Big( |\mathrm{pos} - l| \cdot Q(l, r) + V(l, r, \mathrm{left}), ;; |\mathrm{pos} - r| \cdot Q(l, r) + V(l, r, \mathrm{right}) \Big).$$ By Lemma 3.1, $\Phi(l, r, l) = V(l, r, \mathrm{left})$ and $\Phi(l, r, r) = V(l, r, \mathrm{right})$.

We prove by structural induction on $w$ that whenever $L \le l \le r \le R$, $(\mathrm{pos} < l \implies l = L)$, $(r < \mathrm{pos} \implies r = R)$, and $w$ starting at $\mathrm{pos}$ visits every cell in $[a, b] \setminus [l, r]$: $$\Phi(l, r, \mathrm{pos}) \le \mathrm{remExpectedTime}(l, r, \mathrm{pos}, w) := \sum_{x \in [a, b] \setminus [l, r]} p(x) , T_w(x; \mathrm{pos}).$$

- **Base case ($w = []$)**: No unsearched cell in $[a, b] \setminus [l, r]$ can exist (since any such $x$ would have to equal $\mathrm{pos}$, contradicting the boundary implications). Hence $Q(l', r') = 0$ for all $[l', r'] \supseteq [l, r]$, so $V(l, r, \cdot) = 0$ and $\Phi(l, r, \mathrm{pos}) = 0 \le \mathrm{remExpectedTime}$.
- **Inductive step ($w = s :: ss$, $\mathrm{pos}' = \mathrm{pos} + s$)**: Because $\mathrm{pos} \neq x$ for every $x \in [a, b] \setminus [l, r]$, taking step $s$ contributes exactly $Q(l, r)$ to the remaining expected time:
  1. If $\mathrm{pos}' = l - 1$ and $L < l$: then $\mathrm{pos} = l$ and $s = -1$, cell $l - 1$ is discovered immediately at $\mathrm{pos}'$, and by the Bellman equation $\Phi(l, r, l) = V(l, r, \mathrm{left}) \le Q(l, r) + V(l - 1, r, \mathrm{left}) = Q(l, r) + \Phi(l - 1, r, l - 1)$.
  1. If $\mathrm{pos}' = r + 1$ and $r < R$: symmetrically, $\Phi(l, r, r) = V(l, r, \mathrm{right}) \le Q(l, r) + \Phi(l, r + 1, r + 1)$.
  1. Otherwise (staying inside $[l, r]$ or past an already-reached boundary): since $|\mathrm{pos} - l| \le 1 + |\mathrm{pos}' - l|$ and $|\mathrm{pos} - r| \le 1 + |\mathrm{pos}' - r|$, we have $\Phi(l, r, \mathrm{pos}) \le Q(l, r) + \Phi(l, r, \mathrm{pos}')$.

Applying the induction hypothesis to $ss$ completes the inductive step. Setting $l = r = \mathrm{pos} = 0$ gives $V(0, 0, \mathrm{right}) = \Phi(0, 0, 0) \le \mathrm{remExpectedTime}(0, 0, 0, w) = \mathbb{E}[T_w]$. $\blacksquare$

### Theorem 3.3 (Exact Achievability & Zigzag Turning-Point Optimality)

Tracing the argmin actions of the Bellman recurrence from $(0, 0, \mathrm{right})$ produces an elementary move sequence whose compressed extremal points form a zigzag waypoint list $W = [t_1, t_2, \dots, t_k]$ (with strict direction-change points $[t_1, \dots, t_{k-1}]$). The induced zigzag walk $w_{\mathrm{DP}} = \mathrm{walkFromWaypoints}(W)$ covers $[a, b]$ and satisfies $$\mathbb{E}[T_{w_{\mathrm{DP}}}] = V(0, 0, \mathrm{right}) = \min_{w \text{ covers } [a, b]} \mathbb{E}[T_w].$$

**Proof.** By induction on $k = (l - L) + (R - r)$, walking straight from $\mathrm{pos} \in [l, r]$ to the chosen next boundary ($l - 1$ or $r + 1$) passes only through already-inspected cells in $[l, r]$ before reaching the new cell, adding exactly $|\mathrm{target} - \mathrm{pos}| \cdot Q(l, r)$ to the expected time and covering the new boundary cell. Because consecutive expansions in the same direction concatenate into a single straight segment (`segmentSteps_append_left` / `segmentSteps_append_right`), compressing consecutive same-direction moves into turning points yields the exact same step sequence `walkFromWaypoints (dpWaypoints D) = dpWalk D`. Combining with Theorem 3.2 establishes global optimality. $\blacksquare$

## 4. Complexity Analysis

Let $n = R - L = \max(b, 0) - \min(a, 0)$.

- Precomputing prefix sums of $p$ on $[L, R]$ takes $O(n)$ time, after which each query $Q(l, r) = 1 - (\mathrm{pref}[r+1] - \mathrm{pref}[l])$ takes $O(1)$ time.
- There are $\frac{(n+1)(n+2)}{2}$ intervals $[l, r] \subseteq [L, R]$ and $2$ sides (`left`, `right`), giving $O(n^2)$ DP states.
- Filling the table by decreasing width $w = n, n - 1, \dots, 0$ computes each state in $O(1)$ time, for $O(n^2)$ total time and $O(n^2)$ space.
- Reconstructing the optimal waypoints and turning points from $(0, 0, \mathrm{right})$ takes $O(n)$ time.

## 5. Worked Benchmark Examples

All five examples below are formally verified in `Examples.lean` by Lean's kernel:

| **Distribution** | **Bounds $(a, b)$** | **Optimal $\mathbb{E}[T]$** | **Waypoints** | **Turning Points** | **Notes** |
| --- | --- | --- | --- | --- | --- |
| Uniform on $[-1, 1]$ | $(-1, 1)$ | $4/3 \approx 1.3333$ | `[-1, 1]` | `[-1]` | 1 reversal |
| Uniform on $[-2, 2]$ | $(-2, 2)$ | $14/5 = 2.8000$ | `[-2, 2]` | `[-2]` | 1 reversal |
| Geometric decay ($32, 8, 2, 1$ on $\pm 1,\dots,\pm 4$) | $(-4, 4)$ | $152/43 \approx 3.5349$ | `[-1, 2, -4, 4]` | `[-1, 2, -4]` | 3 reversals; beats naive `[-4, 4]` ($230/43$) |
| Asymmetric ($1, 4, 1, 4, 2, 1$ on $-2,\dots,3$) | $(-2, 3)$ | $3$ | `[-1, 3, -2]` | `[-1, 3]` | 2 reversals |
| One-sided ($1/2, 1/4, 1/4$ on $2, 3, 4$) | $(2, 4)$ | $11/4 = 2.7500$ | `[4]` | `[]` | 0 reversals ($0 \notin [a, b]$) |
