# Formal Proofs — N-Person 1D Discrete Finite Particle Search

This document gives the complete, self-contained mathematical proofs of the main theorems formalized in Lean 4 across `ProblemStatement.lean`, `NToTwoReduction.lean`, and `OptimalSolver.lean`.

## 1. Model & Definitions

Let $D$ be a finite discrete probability distribution supported on $[a, b] \subset \mathbb{Z}$, with $p(x) \ge 0$ and $\sum_{x=a}^{b} p(x) = 1$. Let $\mathrm{supp}(D) = {x \in [a, b] : p(x) > 0}$.

An **$N$-person strategy** ($N \ge 1$) is a tuple of $N$ deterministic trajectories $Y = (y_1, \dots, y_N)$ starting and ending at $0$, where each $y_i$ is a **parity-consistent unit-step trajectory (**`**ParityTraj**`**)**:

1. Every step satisfies $y_i(t+1) - y_i(t) \in {-1, 0, +1}$.
1. Whenever $y_i(t) \neq 0$, we have $y_i(t) \equiv t \pmod 2$. (In particular, every pure $\pm 1$ trajectory ending at $0$ is a `ParityTraj`, and no `ParityTraj` can ever pause at a nonzero cell.)
1. There exists a finite length $L_i$ such that $y_i(t) = 0$ for all $t \ge L_i$.

When the particle is at $x \in \mathrm{supp}(D)$:

- **First discovery time**: $t_0(x) = \min {t \ge 0 : \exists i,, y_i(t) = x}$.
- **Light-cone interception cost for agent $j$**: $$T_j(x, t_0) = \min\big{, t + |y_j(t)| ;:; t \ge t_0,; |y_j(t) - x| \le t - t_0 ,\big}.$$ Once the finder discovers $x$ at time $t_0$, the finder (or any informed agent) can move at speed $1$ toward agent $j$, reaching agent $j$ at time $t$ if and only if $|y_j(t) - x| \le t - t_0$, after which both walk straight back to $0$ arriving at time $t + |y_j(t)|$. Notice that at $t = \max(L_j, t_0 + |x|)$, $y_j(t) = 0$ and $|0 - x| = |x| \le t - t_0$, so the minimum always exists and is attained in $[t_0, \max(L_j, t_0 + |x|)]$.
- **Completion time**: $T(x \mid Y) = \max_{1 \le j \le N} T_j(x, t_0(x))$.
- **Objective**: minimize $\mathbb{E}[T(X \mid Y)] = \sum_{x=a}^{b} p(x), T(x \mid Y)$ over all covering $Y$.

## 2. Universal Wireless Lower Bound

**Theorem (**`**wireless_lower_bound**`**).** *For any $N \ge 1$ and any covering $Y$,* $$\mathbb{E}[T(X \mid Y)] \ge 2,\mathbb{E}[|X|].$$

*Proof.* For any $x \in \mathrm{supp}(D)$, let $i_0$ be an agent visiting $x$ at $t_0 = t_0(x)$. By 1-Lipschitzness from $y_{i_0}(0) = 0$, $t_0 \ge |x|$. For any witnessing interception time $t \ge t_0$ of $i_0$ with $|y_{i_0}(t) - x| \le t - t_0$, the reverse triangle inequality gives $$|x| - |y_{i_0}(t)| \le |y_{i_0}(t) - x| \le t - t_0 \implies t + |y_{i_0}(t)| \ge t_0 + |x| \ge 2|x|.$$ Hence $T(x \mid Y) \ge T_{i_0}(x, t_0) \ge 2|x|$. Multiplying by $p(x) \ge 0$ and summing over $x \in [a, b]$ yields $\mathbb{E}[T(X \mid Y)] \ge 2,\mathbb{E}[|X|]$. $\blacksquare$

## 3. Grand Theorem A: Exact $N$-to-$2$ Envelope Reduction

**Theorem (**`**envelope_dominates_N_agents**`**).** *For any $N \ge 2$, any finite discrete distribution $D$, and any covering $N$-person strategy $Y = (y_1, \dots, y_N)$, define the ****clamped 2-agent envelope****:* $$L(t) := \min!\Big(0,; \min_{1 \le i \le N} y_i(t)\Big) \le 0, \qquad R(t) := \max!\Big(0,; \max_{1 \le i \le N} y_i(t)\Big) \ge 0,$$ *and let $E = (L, R, \mathbf{0}, \dots, \mathbf{0})$ be the $N$-person strategy where Agent 1 follows $L$, Agent 2 follows $R$, and Agents $3, \dots, N$ stay at cell $0$ forever. Then:*

1. *$L$ and $R$ are valid *`*ParityTraj*`*s staying on $(-\infty, 0]$ and $[0, +\infty)$ respectively.*
1. *$E$ covers $D$, with $t_0(x \mid E) \le t_0(x \mid Y)$ for every $x \in \mathrm{supp}(D)$.*
1. *For every $x \in \mathrm{supp}(D)$, $T(x \mid E) \le T(x \mid Y)$.*
1. *Consequently, $\mathbb{E}[T(X \mid E)] \le \mathbb{E}[T(X \mid Y)]$.*

### Proof

**Step 1 (Validity of $L$ and $R$).**

- *1-Lipschitz*: Since each $y_i$ is 1-Lipschitz ($|y_i(t+1) - y_i(t)| \le 1$) and $0$ is constant, the pointwise minimum $L(t)$ and maximum $R(t)$ satisfy $|L(t+1) - L(t)| \le 1$ and $|R(t+1) - R(t)| \le 1$.
- *Parity*: Whenever $L(t) \neq 0$, we have $L(t) < 0$, so $L(t) = y_k(t)$ for some $k$ with $y_k(t) \neq 0$. Since $y_k$ is a `ParityTraj`, $L(t) = y_k(t) \equiv t \pmod 2$. The same argument holds for $R(t) > 0$.
- *Return to $0$*: For $t \ge T_{\max} := \max_i L_i$, every $y_i(t) = 0$, so $L(t) = R(t) = 0$.

**Step 2 (Coverage & Earlier Discovery via Discrete IVT).** Let $x \in \mathrm{supp}(D)$ and $t_0 = t_0(x \mid Y)$ with $y_{i_0}(t_0) = x$.

- If $x \ge 0$, then $R(0) = 0 \le x = y_{i_0}(t_0) \le R(t_0)$. Because $R$ changes by at most $1$ per step, by the Discrete Intermediate Value Theorem there exists $s \le t_0$ with $R(s) = x$.
- If $x < 0$, then $L(0) = 0 \ge x = y_{i_0}(t_0) \ge L(t_0)$, so symmetrically there exists $s \le t_0$ with $L(s) = x$.

Thus $E$ covers $x$ and $t_E := t_0(x \mid E) \le t_0$.

**Step 3 (Exact Parity Lemma).** If $x = 0$, then $t_E = 0$ and every agent in $E$ is at $0$ at $t = 0$, so $T(0 \mid E) = 0 \le T(0 \mid Y)$. Assume $x \neq 0$. Since $y_{i_0}(t_0) = x \neq 0$, we have $x \equiv t_0 \pmod 2$, so $t_0 + |x|$ is **even**.

*Claim (*`*agentCompletion_even*`*):* For every $j$, $T_j(x, t_0)$ is **even**.

- Let $t_j \ge t_0$ attain $T_j(x, t_0) = t_j + |y_j(t_j)|$ with $|y_j(t_j) - x| \le t_j - t_0$.
- If $y_j(t_j) \neq 0$, then $y_j(t_j) \equiv t_j \pmod 2$, so $t_j + |y_j(t_j)|$ is even.
- If $y_j(t_j) = 0$, then $|x| \le t_j - t_0 \implies t_j \ge t_0 + |x|$. Suppose for contradiction that $t_j$ is odd. Since $t_0 + |x|$ is even, $t_j - 1 \ge t_0 + |x|$. Consider $y_j(t_j - 1)$:
  - If $y_j(t_j - 1) = 0$, then $t' = t_j - 1$ satisfies $|y_j(t') - x| = |x| \le t' - t_0$ and $t' + 0 = t_j - 1 < t_j$, contradicting minimality of $t_j$.
  - If $y_j(t_j - 1) \neq 0$, then by 1-Lipschitzness $|y_j(t_j - 1)| = 1$ (odd), so by `parity_away`, $t_j - 1$ is odd, forcing $t_j$ to be even — contradiction!

Hence every $T_j(x, t_0)$ is even, so $T^* := T(x \mid Y) = \max_j T_j(x, t_0)$ is **even**, and therefore $T^* + t_0 + |x|$ is **always even**.

**Step 4 (Midpoint Interception Lemma).** We show $T_j(x, t_E) \le T^*$ for each agent $j$ of $E$:

- *Idle agents ($j \ge 3$)*: Always at $0$, met when the finder returns to $0$ at $t_{\text{ret}} = t_E + |x| \le t_0 + |x| \le T^*$.
- *Same-ray agent*: If $x > 0$, Agent 2 ($R$) is the only agent in $E$ that can be at $x > 0$, so $R(t_E) = x$, giving $T_R(x, t_E) \le t_E + |x| \le t_0 + |x| \le T^*$. Symmetrically for $x < 0$ and Agent 1 ($L$).
- *Opposite-ray agent*: Suppose $x > 0$ and consider Agent 1 ($L \le 0$). (The case $x < 0$ and $R \ge 0$ is identical by reflection.) Define the **exact integer midpoint** $$t_m := \frac{T^* + t_0 + x}{2} \in \mathbb{N}.$$ Since $T^* \ge t_0 + x$, we have $t_m \ge t_0 \ge t_E$. For **every** original agent $k \in {1, \dots, N}$, let $t_k \ge t_0$ witness $T_k(x, t_0) \le T^*$, so $|y_k(t_k) - x| \le t_k - t_0$ and $t_k + |y_k(t_k)| \le T^*$.
  - If $t_k \le t_m$: by 1-Lipschitzness, $y_k(t_m) \ge y_k(t_k) - (t_m - t_k) \ge (x - (t_k - t_0)) - (t_m - t_k) = t_0 + x - t_m$.
  - If $t_m \le t_k$: by 1-Lipschitzness and $t_k - y_k(t_k) \le t_k + |y_k(t_k)| \le T^*$, we have $y_k(t_m) \ge y_k(t_k) - (t_k - t_m) \ge t_m - T^* = t_0 + x - t_m$.

Also $0 \ge t_0 + x - t_m$ (since $t_m \ge t_0 + x$? Wait: $t_0 + x - t_m = (t_0 + x - T^*)/2 \le 0$!). Taking the minimum over $0$ and all $k \in {1, \dots, N}$ yields $$t_0 + x - t_m ;\le; L(t_m) ;\le; 0.$$ This single inequality simultaneously verifies **both** conditions at $t = t_m$:

  1. *Interception succeeds*: $|L(t_m) - x| = x - L(t_m) \le t_m - t_0 \le t_m - t_E$.
  1. *Return time $\le T^*$*: $t_m + |L(t_m)| = t_m - L(t_m) \le 2t_m - t_0 - x = T^*$.

Therefore $T_L(x, t_E) \le T^*$. Combining all $N$ agents gives $T(x \mid E) \le T^* = T(x \mid Y)$ pointwise, and hence $\mathbb{E}[T(X \mid E)] \le \mathbb{E}[T(X \mid Y)]$. $\blacksquare$

**Why **`**ParityTraj**`** matters:** If arbitrary odd `stay` steps away from $0$ were permitted, two agents on the same ray with opposite parities could cross between $t_m$ and $t_m + 1$ when $T^* + t_0 + |x|$ is odd, creating a 1-step parity gap for the pointwise envelope. Under `ParityTraj` (which includes all pure $\pm 1$ trajectories and even pauses at $0$), $T^* + t_0 + |x|$ is unconditionally even and the $N$-to-$2$ reduction holds with **zero gap**.

## 4. Grand Theorem B: Finite-Horizon Reduction & Global Optimality

**Theorem (**`**solveOptimalNPeople_isGloballyOptimal**`**).** *For every $N \ge 1$ and every finite discrete distribution $D$ on $[a, b]$, *`*solveOptimalNPeople N D*`* returns a covering $N$-person strategy $Y^*$ such that* $$\mathbb{E}[T(X \mid Y^*)] \le \mathbb{E}[T(X \mid Y)]$$ *for ****every**** covering $N$-person *`*ParityTraj*`* strategy $Y$.*

### Proof

1. **Baseline Upper Bound $U$**:
  - For $N = 1$, let $Y_{\text{base}}$ walk $0 \to -A \to 0 \to B \to 0$ (where $A = \max(0, -a)$, $B = \max(0, b)$).
  - For $N \ge 2$, let $Y_{\text{base}}$ send Agent 1 on $0 \to -A \to 0$, Agent 2 on $0 \to B \to 0$, and Agents $3, \dots, N$ idle at $0$. In both cases $Y_{\text{base}}$ covers $D$ with finite rational expected time $U := \mathbb{E}[T(X \mid Y_{\text{base}})]$.
1. **Markov Cutoff $M$**: Since $\sum_{x=a}^{b} p(x) = 1$, $\mathrm{supp}(D)$ is nonempty and $p_{\min} := \min_{x \in \mathrm{supp}(D)} p(x) > 0$. Define $$M := \left\lfloor \frac{U}{p_{\min}} \right\rfloor \in \mathbb{N}.$$ For any covering $Y$ with $\mathbb{E}[T(X \mid Y)] \le U$ and any $x \in \mathrm{supp}(D)$, $$p_{\min} \cdot T(x \mid Y) \le p(x) \cdot T(x \mid Y) \le \mathbb{E}[T(X \mid Y)] \le U \implies T(x \mid Y) \le M.$$
1. **Horizon Truncation (**`**truncToZero**`**)**: For any `ParityTraj` $w$, define $\mathrm{trunc}_M(w)$ to follow $w$ for its first $M$ steps (padded with $0$ if $\mathrm{len}(w) < M$), reaching $p = w(M)$, and then take $|p|$ unit steps straight back to $0$.
  - $\mathrm{trunc}_M(w)$ is a valid `ParityTraj` with length $M + |w(M)| \le 2M$.
  - It preserves ray containment ($w \le 0 \implies \mathrm{trunc}_M(w) \le 0$, and $w \ge 0 \implies \mathrm{trunc}_M(w) \ge 0$).
  - It agrees with $w$ for all $t \le M$. Since both discovery $t_0(x)$ and all witnessing interception times $t_j$ satisfy $t_0(x), t_j \le T(x \mid Y) \le M$, truncating every trajectory at $M$ preserves coverage and satisfies $T(x \mid Y') \le T(x \mid Y)$ for every $x \in \mathrm{supp}(D)$.
1. **Exact Global Minimization**:
  - If $N = 1$: every optimal strategy is dominated by a `ParityTraj` of length $\le 2M$, which lies in the finite complete list `allParityTrajs (2 * M)`.
  - If $N \ge 2$: by **Grand Theorem A**, every covering $Y$ with $\mathbb{E}[T(X \mid Y)] \le U$ is dominated by its clamped 2-agent envelope $E = \mathrm{embedTwo}(N, L, R)$; truncating $L$ and $R$ at $M$ yields $E' = \mathrm{embedTwo}(N, \mathrm{trunc}_M(L), \mathrm{trunc}_M(R))$ inside the finite complete list `allLeftParityTrajs (2 * M) × allRightParityTrajs (2 * M)` with $\mathbb{E}[T(X \mid E')] \le \mathbb{E}[T(X \mid E)] \le \mathbb{E}[T(X \mid Y)]$.

Therefore, taking the minimum over the finite candidate list (seeded with $Y_{\text{base}}$) is unconditionally globally optimal over all $N$-person `ParityTraj` strategies. $\blacksquare$
