# Natural-Language Proofs: 2-Person Find-and-Return-to-0 Search on `ℤ`

This document accompanies the Lean 4 formalization in `MathCS/FindingRandomParticle/DiscreteFinite/2People/` (`ProblemStatement.lean`, `SyncRoundDP.lean`, `WaveSearch.lean`, and `Examples.lean`).

## 1. Problem Statement and Formal Model

Let $(a, b) \in \mathbb{Z} \times \mathbb{Z}$ with $a \le b$, and let $X \in [a, b]$ have known discrete probability distribution $p : \mathbb{Z} \to \mathbb{Q}*{\ge 0}$ with $\sum*{x=a}^{b} p(x) = 1$.

Two agents (Agent 1 and Agent 2) start at the origin $0 \in \mathbb{Z}$ at time $t = 0$. They can coordinate their strategy beforehand, but **cannot communicate** when in different cells and **cannot leave marks** in cells. At each discrete step $t \to t + 1$, each agent moves by $-1$, $0$ (stay), or $+1$.

Because an agent receives zero new information until it either finds $X$ itself or meets the other agent (who already knows $X$ was found) in the same cell, any deterministic protocol is specified by a pair of **nominal (uninformed) trajectories** $y_1, y_2 : \mathbb{N} \to \mathbb{Z}$ with $y_i(0) = 0$, $|y_i(t+1) - y_i(t)| \le 1$, covering $[a, b]$ jointly and ending at $0$.

When the particle is at $x \in [a, b]$, let $t_1(x)$ and $t_2(x)$ be the first-visit times of $x$ along $y_1$ and $y_2$. Suppose without loss of generality $t_0 = t_1(x) < t_2(x)$. At time $t_0$, Agent 1 is at $x$ and knows $X$ was found; Agent 2 continues along $y_2(t)$ until intercepted. Agent 1 can intercept Agent 2 at time $t \ge t_0$ in cell $y_2(t)$ if and only if $$|y_2(t) - x| \le t - t_0,$$ after which both walk straight back to $0$ in $|y_2(t)|$ steps, finishing at time $t + |y_2(t)|$. Therefore the exact completion time is: $$T(x \mid y_1, y_2) = \min \big{ t + |y_2(t)| ;:; t \ge t_0 \text{ and } |y_2(t) - x| \le t - t_0 \big}.$$ (If $t_1(x) = t_2(x)$, they are already in the same cell $x$ at $t_0$, so $T(x) = t_0 + |x|$.) The objective is to minimize $\mathbb{E}[T(X \mid y_1, y_2)] = \sum_{x=a}^{b} p(x) , T(x \mid y_1, y_2)$.

## 2. Structural Theorems

### Theorem 2.1 (Universal Speed-of-Light / Wireless Lower Bound)

For **every** covering pair of trajectories $(y_1, y_2)$ and every $x \in [a, b]$, $T(x \mid y_1, y_2) \ge 2|x|$, and therefore $$\mathbb{E}[T(X \mid y_1, y_2)] \ge 2 \sum_{x=a}^{b} p(x),|x| = 2,\mathbb{E}[|X|].$$

**Proof.** By the speed limit $|y_i(t)| \le t$, the first discovery time satisfies $t_0 \ge |x|$. For any feasible interception time $t \ge t_0$, the triangle inequality gives $$|x| \le |y_2(t) - x| + |y_2(t)| \le (t - t_0) + |y_2(t)|,$$ so $t + |y_2(t)| \ge t_0 + |x| \ge 2|x|$. Averaging over $p(x)$ yields $\mathbb{E}[T] \ge 2,\mathbb{E}[|X|]$. $\blacksquare$

*(Note: When $0 \notin (a, b)$, i.e., one-sided support such as $[2, 4]$, having Agent 1 wait at $0$ while Agent 2 sweeps $[2, 4]$ achieves $T(x) = 2|x|$ for every $x$, tightly matching this universal lower bound!)*

### Theorem 2.2 (Exact $(s, r)$-Plane Monotonicity & Opposite-Side Interception)

For any trajectory $y$, define its **slack** $s(t) := t - |y(t)|$ and **return time** $r(t) := t + |y(t)|$.

1. Both $s(t)$ and $r(t)$ are monotonically non-decreasing in $t$.
1. Whenever $x$ and $y_2(t)$ lie on opposite sides of $0$ (i.e., $x \cdot y_2(t) \le 0$), $$|y_2(t) - x| \le t - t_0 \iff s_2(t) \ge t_0 + |x|.$$

**Proof.** Since $|y(t+1) - y(t)| \le 1$, we have $|y(t)| - 1 \le |y(t+1)| \le |y(t)| + 1$, which immediately implies $s(t+1) \ge s(t)$ and $r(t+1) \ge r(t)$. When $x \ge 0$ and $y_2(t) \le 0$, $|y_2(t) - x| = x - y_2(t) = |x| + |y_2(t)|$, so $|y_2(t) - x| \le t - t_0 \iff t_0 + |x| \le t - |y_2(t)| = s_2(t)$. The case $x \le 0, y_2(t) \ge 0$ is symmetric. $\blacksquare$

**Consequence**: During an outward sweep ($|y|$ increasing by $1$), $s(t)$ stays constant while $r(t)$ increases by $2$. During a return sweep ($|y|$ decreasing by $1$), $r(t)$ stays constant while $s(t)$ increases by $2$. Consequently, for separated-ray strategies, the optimal interception time is simply the **first** $t$ with $s_2(t) \ge t_0 + |x|$, yielding $T(x) = r_2(t)$.

## 3. Exact Synchronized Check-In at `0` Dynamic Programming

In a **synchronized check-in plan**, both agents start at $0$ with explored interval $[l, r]$ ($L \le l \le 0 \le r \le R$, where $L = \min(a, 0)$ and $R = \max(b, 0)$). In each round, they pick new targets $(l', r')$ with $L \le l' \le l$, $r \le r' \le R$ (strictly expanding at least one side):

- Let $d_L = -l'$ if $l' < l$ else $0$, $d_R = r'$ if $r < r'$ else $0$, and $D = \max(d_L, d_R)$.
- Agent 1 walks $0 \to l' \to 0$ (duration $2 d_L$) and waits at $0$ until $2 D$.
- Agent 2 walks $0 \to r' \to 0$ (duration $2 d_R$) and waits at $0$ until $2 D$.

By Theorem 2.2:

- Each newly discovered left cell $x \in [l', l)$ reaches $0$ at $2|x|$ and intercepts Agent 2 at $\max(2|x|, 2 d_R)$.
- Each newly discovered right cell $x \in (r, r']$ reaches $0$ at $2x$ and intercepts Agent 1 at $\max(2x, 2 d_L)$.
- Every unsearched cell outside $[l', r']$ incurs the full round delay $2 D$.

Hence the backward Bellman recurrence $$V_{\mathrm{sync}}(l, r) = \min_{\substack{L \le l' \le l,; r \le r' \le R \ (l', r') \neq (l, r)}} \Big( \mathrm{roundCost}(l, r, l', r') + V_{\mathrm{sync}}(l', r') \Big), \qquad V_{\mathrm{sync}}(L, R) = 0$$ computes the **exact** minimum over all synchronized check-in plans in $O(n_L^2 n_R^2)$ time (`syncDP_optimal` in `SyncRoundDP.lean`).

For symmetric distributions ($p(-d) = p(+d)$ on $[-n, n]$) with symmetric rounds $d_L = d_R = p$, this simplifies to the $O(n^2)$ recurrence (`symFullReturnDP`): $$V_{\mathrm{sym}}(d) = \min_{d < p \le n} \Big( 2p \cdot Q(d) + V_{\mathrm{sym}}(p) \Big), \qquad Q(d) = \sum_{|x| > d} p(x).$$

## 4. Beyond Synchronized Check-Ins: Asynchronous Waves & Partial Retreats

Surprisingly, synchronized check-ins at $0$ are **not** always globally optimal on general asymmetric distributions:

1. **Asynchronous check-ins** (`async_strictly_beats_sync` in `Examples.lean`): On $[-3, 3]$ with weights $(-3: 9, -2: 2, -1: 15, 0: 0, 1: 4, 2: 13, 3: 3)/46$, the best synchronized plan achieves $\frac{127}{23} \approx 5.5217$, whereas having Agent 1 do a single sweep $0 \to -3 \to 0$ while Agent 2 does three check-ins $0 \to 1 \to 0 \to 2 \to 0 \to 3 \to 0$ achieves $\frac{117}{23} \approx 5.0870$ (Agent 1 catches Agent 2 at $(0, t = 2)$ when $X = -1$ without turning around!).
1. **Partial retreats (meeting away from **`**0**`**)**: On certain depth-4 distributions, retreating partway toward $0$ (e.g. peak $2 \to$ retreat to $1 \to$ peak $4 \to 0$) strictly beats all full-return-to-$0$ wave schedules.

`WaveSearch.lean` provides `solveBestWavePair` to search both asynchronous full-return waves and general partial-retreat waves using the exact face-to-face completion evaluator.

## 5. Worked Solution: Binomial Distribution on $[-5, 5]$

Consider $X + 5 \sim \mathrm{Binomial}(10, 1/2)$, so $p(k) = \binom{10}{k+5} / 1024$ for $k \in {-5, \dots, 5}$ (highest probability at $0$: $p(0) = \frac{252}{1024} = \frac{63}{256}$):

| **Strategy** | **Schedule** | **Expected Return Time $\mathbb{E}[T]$** | **Decimal** |
| --- | --- | --- | --- |
| Wireless / speed-of-light lower bound | $2,\mathbb{E}[ | X | ]$ (impossible without radio) |
| **Optimal 2-Person Face-to-Face** | **Check-ins at **`**0**`**: **`**[(-1,1), (-2,2), (-3,3), (-4,4), (-5,5)]**` | **$955 / 256$** | **$3.730469$** |
| 3-round synchronized check-in | `[(-1,1), (-3,3), (-5,5)]` | $969 / 256$ | $3.785156$ |
| 1-person (or 2 walking together) | Optimal 1-person zigzag + return to `0` | $2377 / 512$ | $4.642578$ |
| 2-round synchronized check-in | `[(-1,1), (-5,5)]` | $633 / 128$ | $4.945313$ |
| Naive 2-person (no intermediate check-in) | `[(-5,5)]` (`0 → ±5 → 0`) | $965 / 128$ | $7.539063$ |

For the optimal strategy `[(-1, 1), (-2, 2), (-3, 3), (-4, 4), (-5, 5)]`, the per-cell completion times are:

- $x = 0$: $0$
- $x = \pm 1$: $2$ (probability $420/1024$)
- $x = \pm 2$: $6$ (probability $240/1024$)
- $x = \pm 3$: $12$ (probability $90/1024$)
- $x = \pm 4$: $20$ (probability $20/1024$)
- $x = \pm 5$: $30$ (probability $2/1024$)

Summing gives: $$\mathbb{E}[T] = \frac{0 \cdot 252 + 2 \cdot 420 + 6 \cdot 240 + 12 \cdot 90 + 20 \cdot 20 + 30 \cdot 2}{1024} = \frac{3820}{1024} = \frac{955}{256} = 3.73046875.$$ Exhaustive search over all $120 \times 120 = 14{,}400$ separated-ray wave pairs (including all asymmetric and partial-retreat schedules) confirms `955/256` is the exact optimum across the entire ray-wave class.
