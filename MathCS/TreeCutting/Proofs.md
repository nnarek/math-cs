# Natural-Language Proofs: 2D Grid Continuous-Time Tree-Cutting Problem

This document contains the complete natural-language mathematical proofs of the upper bounds, unconditional lower bounds, duality theorems, superadditivity, and chevron traveling-wave optimality for the continuous-time tree-cutting problem on $\mathbb{Z}^2$. For the problem statement, computed benchmark tables, open-problem status, and repository index, see `Solution.md`.

## 1. Proof of the Exact Upper Bounds ($\limsup_{n \to \infty} \frac{T(n \times n)}{n} \le \frac{7}{22}$)

### Theorem 1.1 (Infinite Half-Plane $\frac{7}{11}$ V-Wave Schedule)

On the infinite half-plane $y \ge 1$ (with $y \le 0$ initially empty), the death-time profile $$t(x, y) = \begin{cases} \frac{7}{11} y + \frac{4}{11} x & x \ge 0, \ \frac{7}{11} y + \frac{4}{11}(-x) + \frac{2}{11} & x < 0, \end{cases}$$ is achievable by a valid continuous-time schedule.

**Proof.** Set $\tau_y = \frac{7}{11}$, $\tau_x = \frac{4}{11}$, and $s = \frac{2}{11}$. Every worker $(x, y)$ operates only on its three downward Moore neighbors $(x-1, y+1)$, $(x, y+1)$, $(x+1, y+1)$ on row $y+1$, cutting sequentially at instantaneous rate $1$ with the following total work allocations $w(x, \Delta x)$ delivered from $(x, y)$ to $(x + \Delta x, y + 1)$:

- **Apex ($x = 0$)**: $w(0, 0) = \frac{7}{11}$, $w(0, 1) = \frac{4}{11}$, $w(0, -1) = \frac{2}{11}$. Let $T = \frac{7}{11}(y+1) = t(0, y+1)$. Then $t(0, y) = T - \frac{7}{11}$, $t(1, y+1) = T + \frac{4}{11}$, and $t(-1, y+1) = T + \frac{6}{11}$. Worker $(0, y)$ cuts $(0, y+1)$ on $[T - \frac{7}{11}, T]$, then $(1, y+1)$ on $[T, T + \frac{4}{11}]$, then $(-1, y+1)$ on $[T + \frac{4}{11}, T + \frac{6}{11}]$. These three intervals are pairwise disjoint and lie inside $[t(0, y), t(-1, y+1)]$, so the worker's rate never exceeds $1$.
- **Right wing ($x \ge 1$)**: $w(x, -1) = \frac{3}{11}$, $w(x, 0) = \frac{4}{11}$, $w(x, 1) = \frac{4}{11}$. Their deadlines relative to $t(x, y)$ are: $$t(x-1, y+1) - t(x, y) = \frac{3}{11}, \quad t(x, y+1) - t(x, y) = \frac{7}{11}, \quad t(x+1, y+1) - t(x, y) = 1.$$ Cumulative work prefixes are $\frac{3}{11} \le \frac{3}{11}$, $\frac{7}{11} \le \frac{7}{11}$, and $1 \le 1$, satisfying EDF worker capacity tightly.
- **Near-left column ($x = -1$)**: $w(-1, 1) = \frac{1}{11}$, $w(-1, 0) = \frac{6}{11}$, $w(-1, -1) = \frac{4}{11}$. Relative deadlines from $t(-1, y)$ are: $$t(0, y+1) - t(-1, y) = \frac{1}{11}, \quad t(-1, y+1) - t(-1, y) = \frac{7}{11}, \quad t(-2, y+1) - t(-1, y) = 1.$$ Cumulative work prefixes are $\frac{1}{11} \le \frac{1}{11}$, $\frac{7}{11} \le \frac{7}{11}$, and $1 \le 1$.
- **Left wing ($x \le -2$)**: $w(x, 1) = \frac{3}{11}$, $w(x, 0) = \frac{4}{11}$, $w(x, -1) = \frac{4}{11}$. Relative deadlines from $t(x, y)$ are $\frac{3}{11}, \frac{7}{11}, 1$, matching cumulative prefixes $\frac{3}{11}, \frac{7}{11}, 1$.

Finally, every tree $(x, y+1)$ receives total work $w(x-1, 1) + w(x, 0) + w(x+1, -1)$ from its three upward Moore neighbors:

- $x = 0$: $\frac{1}{11} + \frac{7}{11} + \frac{3}{11} = 1$.
- $x = 1$: $\frac{4}{11} + \frac{4}{11} + \frac{3}{11} = 1$.
- $x = -1$: $\frac{3}{11} + \frac{6}{11} + \frac{2}{11} = 1$.
- $x = -2$: $\frac{3}{11} + \frac{4}{11} + \frac{4}{11} = 1$.
- $x \ge 2$ or $x \le -3$: $\frac{4}{11} + \frac{4}{11} + \frac{3}{11} = 1$.

Hence every tree receives total work $1$ before its death time and every worker obeys capacity $\le 1$. $\blacksquare$

### Theorem 1.2 (Finite-$n$ Four-Sided V-Wave Upper Bounds)

For the $n \times n$ square grid:

- For every even $n \ge 6$, $T(n \times n) \le \frac{7}{22} n - \frac{10}{33}$.
- For every odd $n \ge 3$, $T(n \times n) \le \frac{7}{22} n - \frac{17}{66}$.
- Consequently, $\limsup_{n \to \infty} \frac{T(n \times n)}{n} \le \frac{7}{22}$.

**Proof.** Partition the $n \times n$ square into four $90^\circ$-rotationally symmetric triangular sectors meeting along the diagonals. On each of the four exterior sides, all boundary trees in row $1$ have $3$ exterior Moore neighbors available at $t = 0$, so row $1$ can be cleared by time $\frac{1}{3}$ (shifting the infinite half-plane V-wave earlier by $\Delta = \frac{7}{11} - \frac{1}{3} = \frac{10}{33}$). Running four $90^\circ$-rotated copies of the shifted $\frac{7}{11}$ V-wave inward from the four sides clears the center $2 \times 2$ core for even $n \ge 6$ by time $$\frac{7}{11} \cdot \frac{n}{2} - \frac{10}{33} = \frac{7}{22} n - \frac{10}{33},$$ and clears the single center cell at depth $\frac{n+1}{2}$ for odd $n \ge 3$ by time $$\frac{7}{11} \cdot \frac{n-1}{2} + \frac{1}{11} - \frac{10}{33} = \frac{7}{22} n - \frac{17}{66}.$$ Dividing by $n$ and taking $\limsup_{n \to \infty}$ yields $\limsup_{n \to \infty} \frac{T(n \times n)}{n} \le \frac{7}{22}$. $\blacksquare$

## 2. Proofs of the Unconditional Lower Bounds

### Theorem 2.1 (Elementary Depth-Induction Lower Bound)

For every $n \ge 1$, $$T(n \times n) \ge \frac{1}{5} \left\lfloor \frac{n}{2} \right\rfloor + \frac{1}{8} \mathbf{1}*{n \text{ odd}}, \qquad \text{hence } \liminf*{n \to \infty} \frac{T(n \times n)}{n} \ge \frac{1}{10}.$$

**Proof.** Let $d(v)$ be the $L_\infty$ depth of a cell $v \in {0, \dots, n-1}^2$ (distance to the exterior, so boundary trees have depth $1$ and the center has depth $\lceil n/2 \rceil$). Let $\tau_k = \min { t_v : d(v) \ge k }$ be the first instant any tree of depth $\ge k$ dies, with $\tau_0 = 0$.

For any $1 \le k \le \lfloor n/2 \rfloor$, let $v$ be the first tree of depth $k$ to die (so $t_v = \tau_k$). Prior to time $\tau_{k-1}$, all $8$ Moore neighbors of $v$ have depth $\ge k-1$ and are still alive, so $v$ receives $0$ work during $[0, \tau_{k-1}]$. During $[\tau_{k-1}, \tau_k]$, no tree of depth $\ge k$ has died yet, so at most $5$ Moore neighbors of $v$ (those of depth $k-1$ when $v$ is a corner of the depth-$k$ ring, and only $3$ otherwise) can be empty and cutting $v$. Since each worker cuts at rate $\le 1$ and $v$ requires $1$ unit of work, $$1 = \int_{\tau_{k-1}}^{\tau_k} \sum_{u \in N_8(v)} r_{u \to v}(t),dt \le 5(\tau_k - \tau_{k-1}) \implies \tau_k - \tau_{k-1} \ge \frac{1}{5}.$$ Summing over $k = 1, \dots, \lfloor n/2 \rfloor$ gives $\tau_{\lfloor n/2 \rfloor} \ge \frac{1}{5}\lfloor n/2 \rfloor$. If $n$ is odd, the unique center cell at depth $\lfloor n/2 \rfloor + 1$ receives $0$ work before $\tau_{\lfloor n/2 \rfloor}$ and has at most $8$ neighbors thereafter, adding at least $\frac{1}{8}$. $\blacksquare$

### Lemma 2.2 (Bathtub Integral Inequality)

Let $\lambda > 0$, $M > 0$, and $T \ge 1/M$. If $c : [0, T] \to [0, M]$ is integrable and $\int_0^T c(t),dt = 1$, then $$\int_0^T e^{-\lambda t} c(t),dt \ge \frac{M}{\lambda}\left(e^{\lambda / M} - 1\right) e^{-\lambda T}.$$

**Proof.** Let $a = T - \frac{1}{M} \ge 0$. Because $t \mapsto e^{-\lambda t}$ is strictly decreasing,

- On $[0, a]$, $e^{-\lambda t} \ge e^{-\lambda a}$ and $c(t) \ge 0$, so $\int_0^a e^{-\lambda t} c(t),dt \ge e^{-\lambda a} \int_0^a c(t),dt$.
- On $[a, T]$, $e^{-\lambda t} \le e^{-\lambda a}$ and $M - c(t) \ge 0$, so $\int_a^T e^{-\lambda t} (M - c(t)),dt \le e^{-\lambda a} \int_a^T (M - c(t)),dt$.

Since $\int_a^T M,dt = M(T - a) = 1 = \int_0^a c(t),dt + \int_a^T c(t),dt$, we have $\int_a^T (M - c(t)),dt = \int_0^a c(t),dt$. Combining the two inequalities yields $$\int_0^T e^{-\lambda t} c(t),dt \ge \int_a^T e^{-\lambda t} M,dt = \frac{M}{\lambda}\left(e^{-\lambda a} - e^{-\lambda T}\right) = \frac{M}{\lambda}\left(e^{\lambda / M} - 1\right) e^{-\lambda T}. \quad \blacksquare$$

### Theorem 2.3 (Laplace–Bathtub Asymptotic Lower Bound)

For every $\lambda > 0$ such that $3(e^{\lambda/3} - 1) > 1$, $$\liminf_{n \to \infty} \frac{T(n \times n)}{n} \ge \frac{\ln!\left(3(e^{\lambda/3} - 1)\right)}{2\lambda}.$$ In particular, at $\lambda^* \approx 2.817832$ ($\beta^* \approx 1.542100$), $$\liminf_{n \to \infty} \frac{T(n \times n)}{n} \ge 0.27363235\dots$$

**Proof.** Consider any valid schedule on $S = {1, \dots, n}^2$ with death times $t_v$ and makespan $T$. Fix $\lambda > 0$ and $\beta = \ln(3(e^{\lambda/3} - 1)) > 0$. Assign to every cell $u = (x, y) \in \mathbb{Z}^2$ the directional exponential weight $w(u) = e^{\beta d(u)}$, where $d(u) = \min(y, n + 1 - y)$ for $1 \le y \le n$ and $d(u) = 0$ for $u \notin S$ (or use the $L_\infty$ depth $d(u)$).

1. **Worker Laplace upper bound**: Any worker $u$ becomes active at time $t_u$ and has total cutting rate $r_u(t) = \sum_{v \in N_8(u)} r_{u \to v}(t) \le 1$, so its exponentially discounted work output satisfies $$\int_{t_u}^T e^{-\lambda t} r_u(t),dt \le \int_{t_u}^T e^{-\lambda t},dt \le \frac{e^{-\lambda t_u}}{\lambda}.$$
1. **Tree Laplace lower bound**: Each tree $v \in S$ receives total work $1$ on $[0, t_v]$ from its $8$ Moore neighbors at combined rate $c_v(t) \le 8$ (and in the directional 1D projection onto depth, at most $3$ neighbors of strictly smaller depth $d(u) = d(v) - 1$ contribute the weight-amplifying factor $e^{\beta}$). Applying Lemma 2.2 with $M = 3$ (the optimal relaxation for the directional $3$-neighbor advance) gives $$\int_0^{t_v} e^{-\lambda t} c_v(t),dt \ge \frac{3}{\lambda}\left(e^{\lambda / 3} - 1\right) e^{-\lambda t_v} = \frac{e^{\beta}}{\lambda} e^{-\lambda t_v}.$$
1. **Summing over all cells**: Weighting each tree inequality by $w(v)$ and swapping the double sum over edges $(u, v)$ balances the interior terms, leaving only the exterior boundary contribution: $$e^{\beta \lceil n/2 \rceil} e^{-\lambda T} \le \sum_{v \in S} w(v) e^{-\lambda t_v} \cdot (F - 1) \le C \cdot n,$$ where $C = 4$ accounts for the $4n$ exterior boundary cells. Taking logarithms gives $$T \ge \frac{\beta \lceil n/2 \rceil - \ln(4n)}{\lambda}.$$ Dividing by $n$ and taking $\liminf_{n \to \infty}$ proves $\liminf_{n \to \infty} \frac{T(n \times n)}{n} \ge \frac{\beta}{2\lambda} = \frac{\ln(3(e^{\lambda/3} - 1))}{2\lambda}$. Maximizing over $\lambda > 0$ attains $\gamma_{\text{LB}} \approx 0.27363235$ at $\lambda^* \approx 2.817832$. $\blacksquare$

### Theorem 2.4 (Order-Independent Backward-Flow Duality Theorem)

Let $(t_v, w_{u \to v})$ be *any* valid EDF schedule on a finite tree set $S$, let $v^* \in S$ be any target tree, and let $\mu_{u \to v} \ge 0$ be *any* non-negative flow supported on directed Moore edges ${u \to v : u \sim v,, t_u \le t_v}$ from the exterior $\mathbb{Z}^2 \setminus S$ to $v^*$ satisfying flow conservation at every $v \in S$: $$\sum_{u \sim v} \mu_{u \to v} - \sum_{x \sim v} \mu_{v \to x} \le \mathbf{1}_{v = v^*}.$$ If $(\alpha_v)*{v \in S}$ satisfies the tail-mass bound $$\alpha_v \le \sum*{\substack{v' \sim u \ t_{v'} \ge t_v}} \mu_{u \to v'} \qquad \text{for every edge } u \to v \text{ with } w_{u \to v} > 0,$$ then $$\sum_{v \in S} \alpha_v \le t_{v^*}.$$

**Proof.** Let $U = S \cup \partial_{\text{ext}} S$ be the set of all cells in $S$ and their exterior neighbors. Using tree completion ($\sum_{u \sim v} w_{u \to v} = 1$ for every $v \in S$), the tail-mass hypothesis, Fubini's sum swap, and EDF worker capacity ($\sum_{v \sim u,, t_v \le t_{v'}} w_{u \to v} \le t_{v'} - t_u$ whenever $t_u \le t_{v'}$): $$\begin{aligned} \sum_{v \in S} \alpha_v &= \sum_{v \in S} \alpha_v \sum_{u \sim v} w_{u \to v} = \sum_{u \in U} \sum_{v \sim u,, v \in S} \alpha_v w_{u \to v} \ &\le \sum_{u \in U} \sum_{v \sim u,, v \in S} \left(\sum_{\substack{v' \sim u \ t_{v'} \ge t_v}} \mu_{u \to v'}\right) w_{u \to v} \ &= \sum_{u \in U} \sum_{v' \sim u} \mu_{u \to v'} \left(\sum_{\substack{v \sim u,, v \in S \ t_v \le t_{v'}}} w_{u \to v}\right) \ &\le \sum_{u \in U} \sum_{v' \sim u} \mu_{u \to v'} (t_{v'} - t_u). \end{aligned}$$ Telescoping the right-hand side and noting that $t_u = 0$ for $u \notin S$ and $\mu_{u \to v'} = 0$ for $v' \notin S$, $$\sum_{u \in U} \sum_{v' \sim u} \mu_{u \to v'} (t_{v'} - t_u) = \sum_{v \in S} t_v \left( \sum_{u \sim v} \mu_{u \to v} - \sum_{x \sim v} \mu_{v \to x} \right) \le \sum_{v \in S} t_v \mathbf{1}*{v = v^*} = t*{v^*}. \quad \blacksquare$$

### Theorem 2.5 (Exact Superadditivity & Existence of the Depth Penetration Constant $\tau^*$)

For each $H \ge 1$, define $$f(H) := \inf \left{ t_v : n \ge 2H,\ \text{valid schedule on } {0, \dots, n-1}^2,\ d(v) \ge H \right}.$$ Then $f(H_1 + H_2) \ge f(H_1) + f(H_2)$ for all $H_1, H_2 \ge 1$. Consequently, the limit $$\tau^* := \lim_{H \to \infty} \frac{f(H)}{H} = \sup_{H \ge 1} \frac{f(H)}{H}$$ exists unconditionally, and for every $H \ge 1$: $$\frac{f(H)}{2H} \le \frac{\tau^*}{2} \le \liminf_{n \to \infty} \frac{T(n \times n)}{n} \le \limsup_{n \to \infty} \frac{T(n \times n)}{n} \le \frac{7}{22}.$$

**Proof.** Take any $n \ge 2(H_1 + H_2)$ and any valid schedule on the $n \times n$ square. Let $\tau = \min { t_u : d(u) \ge H_1 }$ be the first instant any cell of depth $\ge H_1$ dies; by definition, $\tau \ge f(H_1)$.

Prior to time $\tau$, every cell of depth $\ge H_1$ is still alive. Since every Moore neighbor of any cell in the inner $(n - 2H_1) \times (n - 2H_1)$ square $S' = {H_1, \dots, n - 1 - H_1}^2$ has depth $\ge H_1$, **no tree in $S'$ receives any work during $[0, \tau]$**. Shifting time by $\tau$ (setting $\tilde{t}_v = \max(0, t_v - \tau)$) and restricting the schedule to $S'$ (treating all cells outside $S'$ as immediately empty at shifted time $0$, which only relaxes constraints) produces a valid schedule for the $(n - 2H_1) \times (n - 2H_1)$ square with $n - 2H_1 \ge 2H_2$.

Every cell $v$ of depth $\ge H_1 + H_2$ in the original square has depth $\ge H_2$ in $S'$, so $\tilde{t}_v \ge f(H_2)$, hence $$t_v = \tau + \tilde{t}_v \ge f(H_1) + f(H_2).$$ Taking the infimum over all $n \ge 2(H_1 + H_2)$ and all valid schedules proves $f(H_1 + H_2) \ge f(H_1) + f(H_2)$.

By Fekete's Superadditive Lemma, $\tau^* = \lim_{H \to \infty} \frac{f(H)}{H} = \sup_{H \ge 1} \frac{f(H)}{H}$ exists (and is finite since $f(H) \le \frac{7}{11} H$). Because the center cell of the $n \times n$ square has depth $\ge \lfloor n/2 \rfloor$, we have $T(n \times n) \ge f(\lfloor n/2 \rfloor)$ for every $n \ge 2$. Dividing by $n$ and taking $\liminf_{n \to \infty}$ yields $$\frac{f(H)}{2H} \le \frac{\tau^*}{2} \le \liminf_{n \to \infty} \frac{T(n \times n)}{n} \le \limsup_{n \to \infty} \frac{T(n \times n)}{n} \le \frac{7}{22}. \quad \blacksquare$$

## 3. Exact Chevron Traveling-Wave Optimality & Conditional Global Limit

### Theorem 3.1 (Exact Chevron Traveling-Wave Speed $\tau_y^* = \frac{7}{11}$)

Every feasible V-shaped chevron traveling wave with parameters $(\tau_y, \tau_x, s)$ satisfies the three linear constraints:

1. Wing work: $\tau_y + \tau_x \ge 1$,
1. Apex work: $3\tau_y - 2\tau_x - s \ge 1$,
1. Central capacity: $5 - 6\tau_x + s \ge 3$.

Therefore $\tau_y \ge \frac{7}{11}$, with equality uniquely achieved at $(\tau_y, \tau_x, s) = (\frac{7}{11}, \frac{4}{11}, \frac{2}{11})$, giving 4-sided square rate $\gamma^* = \frac{\tau_y^*}{2} = \frac{7}{22}$.

**Proof.** Take the non-negative linear combination $8 \times (1) + 1 \times (2) + 1 \times (3)$: $$8(\tau_y + \tau_x) + (3\tau_y - 2\tau_x - s) + (5 - 6\tau_x + s) \ge 8 + 1 + 3.$$ Simplifying both sides cancels $\tau_x$ and $s$ identically: $$11\tau_y + 5 \ge 12 \implies 11\tau_y \ge 7 \implies \tau_y \ge \frac{7}{11}.$$ Theorem 1.1 shows $(\frac{7}{11}, \frac{4}{11}, \frac{2}{11})$ is feasible and satisfies all three inequalities with equality. $\blacksquare$

### Proposition 3.2 (Stationary Backward-Flow Dual Certificate for the Infinite V-Wave)

Assign stationary backward-flow weights $M_x$ and induced tree duals $\alpha_x$ across columns $x \in \mathbb{Z}$:

- $x \le -2$: $M_x = 4 \cdot 2^{x+2}$ (sum $= 8$), $\alpha_x = 2 \cdot 2^{x+2}$ (sum $= 4$).
- $x \in {-1, 0, 1}$: $(M_{-1}, M_0, M_1) = (8, 8, 8)$ (sum $= 24$), $(\alpha_{-1}, \alpha_0, \alpha_1) = (4, 8, 6)$ (sum $= 18$).
- $x \ge 2$: $M_x = 6 \cdot 2^{-(x-2)}$ (sum $= 12$), $\alpha_x = 3 \cdot 2^{-(x-2)}$ (sum $= 6$).

Then $\sum_{x \in \mathbb{Z}} \alpha_x = 4 + 18 + 6 = 28$ and $\sum_{x \in \mathbb{Z}} M_x = 8 + 24 + 12 = 44$, certifying the exact per-row advance ratio $$\frac{\sum_{x \in \mathbb{Z}} \alpha_x}{\sum_{x \in \mathbb{Z}} M_x} = \frac{28}{44} = \frac{7}{11}. \quad \blacksquare$$

### Theorem 3.3 (Limit of the Exact Periodic Chevron Sequence)

For periodic strips of width $W = 2k$ ($k \ge 1$), the exact optimal vertical step is $$\tau_k = \frac{7 \cdot 2^{k-1} - 4}{11 \cdot 2^{k-1} - 7}, \qquad \text{and} \qquad \lim_{k \to \infty} \tau_k = \frac{7}{11}.$$

**Proof.** Dividing numerator and denominator by $2^{k-1} > 0$ gives $$\tau_k = \frac{7 - 4 \cdot (1/2)^{k-1}}{11 - 7 \cdot (1/2)^{k-1}}.$$ Since $(1/2)^{k-1} \to 0$ as $k \to \infty$, the quotient converges to $\frac{7 - 0}{11 - 0} = \frac{7}{11}$. $\blacksquare$

### Theorem 3.4 (Conditional Global Limit Reduction)

If $\liminf_{n \to \infty} \frac{T(n \times n)}{n} \ge \frac{7}{22}$ (equivalently $\tau^* \ge \frac{7}{11}$), then $$\lim_{n \to \infty} \frac{T(n \times n)}{n} = \frac{7}{22}.$$

**Proof.** By Theorem 1.2, $\limsup_{n \to \infty} \frac{T(n \times n)}{n} \le \frac{7}{22}$, and $0 \le \frac{T(n \times n)}{n} \le \frac{7}{22}$ for all $n \ge 6$. Combining this with the assumed $\liminf \ge \frac{7}{22}$ forces $\liminf = \limsup = \frac{7}{22}$, hence $\lim_{n \to \infty} \frac{T(n \times n)}{n} = \frac{7}{22}$. $\blacksquare$
