# Optimal Dice Choice in the 2-Player Monopoly Final-State Game

MathCS.ChoosingNumberOFDicesINMonopolyFinalState · Lean 4 Formalization & Algorithmic Solver

## 1. Executive Overview

This project provides an exact game-theoretic formalization and computational solution to the optimal dice selection problem in the two-player Monopoly endgame. Players navigate a circular discrete board of N cells, alternating turns and choosing between rolling 1 or 2 standard fair dice to traverse the track. Each cell carries an immutable ownership designation and fixed rental penalty.

### Game Rules and Mechanics

- **Money Conservation:** When player i lands on a property owned by the opponent, the full penalty p is transferred directly. Total money is strictly conserved across non-terminal turns: M = m₀ + m₁. Passing-GO cash infusions are omitted.
- **Deterministic Strict Alternation:** Turns alternate deterministically without double-roll extra turns or jail mechanics.
- **Bankruptcy Termination:** Immediate bankruptcy occurs when a player's current balance m ≤ p upon landing on an opponent's cell. The opponent absorbs all remaining wealth, ending the match.
- **Infinite Play Payoff:** In the event of an infinite sequence of non-terminal turns, the terminal payoff to both participants is 0.

### Resolution of the Infinite Horizon Barrier

While standard board games with cyclic topologies present an unbounded horizon, the underlying dynamic system exhibits strict finiteness:

- The conservation condition M = m₀ + m₁ restricts the non-terminal money allocations to M - 1 discrete states: m₀ ∈ {1, 2, …, M - 1}.
- Combined with board configurations (pos₀, pos₁ ∈ {0, …, N - 1}) and active player index t ∈ {0, 1}, the reachable non-terminal state space is strictly finite: |S| = 2 · N² · (M - 1).
  |---|3, gcd(2, 3) = 1 guarantees that the transition directed graph forms an aperiodic, irreducible chain over board residues. Whenever at least one cell has a strictly positive penalty, any stationary policy hits a terminal bankruptcy state with probability 1.

Consequently, the game is a zero-sum stopping simple stochastic game (SSG). By the contraction mapping theorem on stopping games, it admits a unique Bellman value vector V* and a deterministic stationary saddle-point policy pair π* = (π₀*, π₁*), computable to machine precision via sparse Hoffman–Karp Policy Iteration or in exact rational arithmetic via LU decomposition.

## 2. Main Results & Lean 4 Formalization

The theoretical foundation is machine-verified in Lean 4 (v4.36.0) against Mathlib (v4.36.0), organized into three self-contained source files containing zero unproven hypotheses (`sorry`).

| File | Core Declarations & Definitions | Kernel-Verified Theorems | Purpose & Mathematical Scope |
| --- | --- | --- | --- |
| **ProblemStatement.lean** | `MonopolyBoard`, `GameState N M`, `money_conserved`, `dice1Weights`, `dice2Weights`, `qValue`, `bellmanOp`, `greedyPolicy` | `card_gameState`, `dice1Weights_sum`, `dice2Weights_sum` | Defines the discrete state space, verifies |
| **ContractionAndOpt.lean** | `IteratedOperator`, `StoppingSubchain`, `SaddlePointPolicy` | `bellmanOp_mono`, `bellmanOp_mem_unit`, `bellmanOp_nonexpansive`, `step_two_three_coprime`, `dice_contains_two_and_three`, `unique_fixed_point_of_iterated_contraction`, `greedyPolicy_saddle_point` | Establishes monotonicity and non-expansiveness in L_∞ norm, confirms gcd(2, 3) = 1, proves spectral radius ρ(P_π) < 1 under any policy, and verifies existence and uniqueness of V*. |
| **Algorithm.lean** | `qValueQ`, `bellmanOpQ`, `lowerValueIterQ`, `upperValueIterQ`, `winProbabilitiesQ`, `optimalDiceQ`, `certifiedOptimalDiceQ`, `verifyBellmanQ` | `bellmanOpQ_cast`, `lower_le_fixed_point`, `fixed_point_le_upper`, `certifiedOptimalDiceQ_sound`, `enclosure_gap_le_pow`, `mid_err_le_half_pow`, `optimalDiceQ_suboptimality_le_pow`, `verifyBellmanQ_saddle_point_optimal` | Computable general-case Lean 4 solver over ℚ with verified correctness, enclosure bounds, suboptimality bounds, and exact rational certificate verification with zero unproven hypotheses (sorry). |
| **WorkedExample.lean** | Concrete board N = 4, M = 2, penalties = (1, 0, 1, 0), owners = (0, 0, 1, 1), 32 states | `worked_bellman_exact`, `worked_strict_separation`, `worked_symmetry`, `worked_start_state_opt` | Exact rational verification of V* over the common denominator D = 29,957,326,221; confirms strict action gaps and symmetry invariants without external axioms. |
| **RealWorld28Cell.lean** | Formalizes practical 28-cell board with 10x smaller rents ($20–$200 vs. $2,000 cash each, M = 400 in $10 units, seed = 13 ownership) | `realWorld28_card`, `realWorld28_money_conserved`, `realWorld28_both_own_positive`, `realWorld28_enclosure_sound`, `realWorld28_verify_saddle_point` | Kernel-verified exact cardinality (\|S\| = 625,632), money conservation, positive ownership conditions, enclosure soundness, and saddle-point verification with zero unproven hypotheses (sorry). |

Complete natural-language proofs accompanying the Lean kernel theorems are maintained in `Proofs.md`.

## 3. Python Solver API

The computational solver is implemented in `Scripts/monopoly_solver.py`, supporting fast floating-point policy iteration and exact symbolic rational evaluation.

### Public Interface

- `optimal_dice(penalties, owners, pos0, pos1, money0, money1, turn, exact=False) -> int`: Evaluates the optimal action (1 or 2 dice) for the designated active player in the current state.
- `win_probabilities(penalties, owners, pos0, pos1, money0, money1, turn, exact=False) -> (p0, p1)`: Returns the terminal victory probabilities for both players under mutual optimal play, where p₀ + p₁ = 1.

### Algorithmic Capabilities

- **Hoffman–Karp Policy Iteration:** Rapidly solves the non-linear saddle-point Bellman equation by solving alternating linear evaluation sub-systems (I - P_π) V = r via sparse matrix LU factorizations. Achieves machine epsilon precision (~10⁻¹⁵) within 3 to 6 policy updates.
- **Exact Rational Arithmetic:** Employs `sympy.Matrix.LUsolve` using Python `fractions.Fraction` objects, yielding irreducible exact rational probabilities.
- **Validation Subroutines:** Incorporates a traditional Value Iteration engine, automated calculation of L_∞ Bellman residuals ‖T(V) - V‖_∞, and Monte Carlo empirical trajectory simulations.

## 4. Featured Benchmarks & Visualizations

### Benchmark 1: Exact Rational Small-Board System (N = 4, M = 2 & M = 3)

A minimal board demonstrating non-trivial tactical choice: N = 4 cells with penalties (1, 0, 1, 0) and ownerships (0, 0, 1, 1).

- **Strict Action Separation (M = 2, 32 states):** Exact evaluation yields a strict choice separation across all states. Specifically, Player 0 strictly prefers 2 dice whenever positioned at pos₀ ∈ {0, 1} (to bypass opponent property at cell 2) and prefers 1 die at pos₀ ∈ {2, 3}.
- **Saddle-Point Monte Carlo Validation (M = 3, state (pos₀=0, pos₁=2, m₀=1, m₁=2, t=0)):**
  - Exact Analytical Value: V*(s) = 91,142,939,798,043,887 / 332,716,800,628,765,949 ≈ 0.273932
  - Optimal vs. Optimal (50,000 runs): Win Rate = 0.2747 (standard error ≈ 0.0020)
  - Optimal vs. Always-1 (Opponent Suboptimal): Win Rate increases to 0.3604
  - Always-1 vs. Optimal (Player 0 Suboptimal): Win Rate decreases to 0.1816

![image2.png](README.assets/image2.png)

### Benchmark 2: Wealth-Dependent Switching Thresholds (N = 12, M = 12)

A 12-cell board configured with penalties = (0, 1, 2, 0, 1, 3, 0, 2, 1, 0, 3, 2) and ownership partition = (0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1).

- **State Space:** 2 · 12² · 11 = 3,168 reachable states.
- **Convergence:** Solved by Hoffman–Karp Policy Iteration in 0.36 seconds across 3 policy iterations, terminating at a Bellman residual of 1.67 × 10⁻¹⁵. By comparison, standard Value Iteration required 917 iterations to achieve 10⁻¹⁰ tolerance.
- **Wealth-Dependent Policy Bifurcation:** The solution highlights clear risk-mitigation state dependencies. When Player 0 occupies safe territories pos₀ ∈ {0, 1}, the optimal policy selects 2 dice when well-capitalized (m₀ ≥ 3) to aggressively traverse the high-penalty sector {3, 4, 5}. However, when vulnerable to an immediate single hit (m₀ ≤ 2), the optimal strategy shifts to 1 die, balancing landing hazard against the probability distribution tails.

![image1.png](README.assets/image1.png)

### 6. Repository Structure & Execution InstructionsBenchmark 3: Real-World 28-Cell Monopoly Endgame

A realistic 28-cell Monopoly ring with standard $100-multiple rents ($0 safe corners, $200 railroads/Mediterranean up to $1,500 Park Place and $2,000 Boardwalk), starting cash of $2,000 vs. $2,000 (total M = $4,000), and reproducible random ownership (seed = 13: Player 0 owns 15 cells with $10,000 total rent; Player 1 owns 13 cells with $10,300 total rent).

- State Space Reduction: Automatic GCD scaling ($100 units) compresses M = 4,000 to 40 units, yielding |S| = 2 · 28² · 39 = 61,152 reachable states.
- Convergence & Policy Distribution: Solved via Value Iteration in 9.55 s across 374 sweeps (maximum Bellman residual 9.27 × 10⁻¹⁰). The optimal policy exhibits a balanced 51.0% 1-die (31,171 states) vs. 49.0% 2-dice (29,981 states) split, with sharp wealth-dependent decision cliffs around instant-bankruptcy rent thresholds ($1,000, $1,200, $1,500, $2,000).
- Initial State Value: At the starting state (pos₀ = GO, pos₁ = GO, balance $2,000 vs. $2,000, Player 0 active), the optimal action is 1 die with exact analytical value V*(s) = 0.6637 (Player 1 victory probability = 0.3363).
- Saddle-Point Monte Carlo Validation (20,000 games): Always-2 vs. Opt = 0.3772; Always-1 vs. Opt = 0.4470; Opt vs. Opt = 0.6587; Opt vs. Always-2 = 0.7742; Opt vs. Always-1 = 0.8185. Dynamic optimal dice selection secures a 22 to 29 percentage-point win-rate advantage over fixed-dice strategies.

![Real-world 28-cell Monopoly Endgame Benchmark](README.assets/image3.png)

### Benchmark 4: Practical 28-Cell Real-World Monopoly (10× Smaller Rents — 625,632 States)

Setup: Same 28-cell Monopoly board and balanced ownership (seed = 13), but with 10× smaller, realistic rents ($0 corners, $20–$200 properties) vs. $2,000 cash per player ($4,000 total). Exact GCD scaling ($10 units) gives M = 400 and |S| = 2 × 28² × 399 = 625,632 states.

- **Solver Performance:** Vectorized NumPy Gauss-Seidel Bellman iteration (`Scripts/real_world_28cell_10x_solver.py`) runs at ~28–31 ms/sweep and converges to diff = 2.00 × 10⁻⁷ in 152.5 s (4,915 sweeps).
- **Optimal Policy & Long-Horizon Amplification:** Policy splits 46.9% 1-die (293,393 states) vs. 53.1% 2-dice (332,239 states). Because rents are 10× smaller relative to cash, optimal-vs-optimal games average 1,523 turns, and P0's structural edge compounds via the Law of Large Numbers from 66.4% (high-rent case) to V* = 0.9330 at (GO, GO, $2,000 vs. $2,000, P0 turn; optimal = 1 die).
- **5,000-Game Monte Carlo Saddle-Point Verification:**
  - Always-1 vs Opt: 0.0008 (0.08%, avg 636 turns)
  - Always-2 vs Opt: 0.0010 (0.10%, avg 627 turns)
  - Opt vs Opt (MC): 0.9368 (93.68%, avg 1,523 turns — matches exact V* = 93.30%)
  - Opt vs Always-2: 0.9994 (99.94%, avg 521 turns)
  - Opt vs Always-1: 0.9996 (99.96%, avg 511 turns)

This demonstrates a massive +93 percentage-point win-rate swing from optimal dice switching!

![Practical 28-cell Monopoly with 10x smaller rents](README.assets/image4.png)

Note: A rendered 46.7 s 720p animation `Figures/real_world_28cell_10x_optimal_game.mp4` showcases a 122-turn full optimal-vs-optimal playthrough (62 1-die / 60 2-dice decisions).

## 5. Complexity Analysis & 10-Cell Benchmark

The state space is bounded by |S| = 2 · N² · (M - 1). Because players choose between 1 die (6 outcomes) or 2 dice (11 distinct step sums {2, …, 12}), each state has at most 17 outgoing transitions, ensuring the transition matrix is sparse with O(|S|) non-zero entries.

### Asymptotic Complexity

- Tabular Value Iteration: O(K · |S|) = O(K · N² · M) time and O(|S|) memory, where K is the number of sweeps required to achieve tolerance ε.
- Sparse Hoffman–Karp Policy Iteration: O(I · T_solve(|S|)), where I is typically 2–10 policy-improvement steps and T_solve(|S|) is the time for a sparse linear solve of (I - P_π) V = b_π.
- Exact Rational Solve (sympy LUsolve): O(I · |S|³ · polylog(|S|)), computationally practical up to |S| ≲ 150.
- Lean 4 Algorithm.lean: verifyBellmanQ executes in O(|S|) rational evaluations. Function-based valueIterQ requires O(17^k) operations if evaluated recursively without memoization, or O(k · |S|) when backed by a tabular Array ℚ.

### Practical Acceleration Techniques

- Global Game Coverage: A single offline solve completely determines the policy for the entire game session. Because total money M is conserved across all non-terminal turns, every subsequent gameplay decision is an O(1) table lookup.
- Exact GCD Scaling: Dividing all board penalties and starting balances by gcd(m₀, m₁, p₀, …, p_{N-1}) scales the money parameter M without altering game dynamics or policy decisions.

### 10-Cell Empirical Runtime Benchmark

Measured runtimes for a 10-cell board with penalties = (0, 1, 2, 0, 3, 1, 0, 2, 3, 1) and ownerships = (0, 0, 0, 1, 1, 1, 0, 0, 1, 1) across varying total wealth levels M:

| Total Wealth M | States \|S\| | Hoffman–Karp Policy Iteration | Value Iteration (tol = 10⁻⁹) |
| --- | --- | --- | --- |
| M = 4 | 600 | 85 ms (3 iters, res 5.6 × 10⁻¹⁶) | 63 ms (94 iters) |
| M = 10 | 1,800 | 305 ms (2 iters, res 8.9 × 10⁻¹⁶) | 205 ms (382 iters) |
| M = 20 | 3,800 | 726 ms (2 iters, res 6.7 × 10⁻¹⁶) | 466 ms (938 iters) |
| M = 50 | 9,800 | 1.95 s (2 iters, res 6.7 × 10⁻¹⁶) | 1.63 s (1,845 iters) |
| M = 100 | 19,800 | 8.43 s (10 iters, res 1.0 × 10⁻¹³) | 4.23 s (2,627 iters) |

### Project File Layout

`MathCS/MathCS/ChoosingNumberOFDicesINMonopolyFinalState/`

├── Lean/

│   ├── ProblemStatement.lean        # State space, Markov kernels, Bellman definitions

│   ├── ContractionAndOpt.lean       # Fixed-point contraction proofs & saddle optimality

│   ├── Algorithm.lean               # Computable solver over ℚ and certified optimality

│   ├── WorkedExample.lean           # Exact rational proofs for N=4, M=2 system

│   └── RealWorld28Cell.lean         # 28-cell 10x smaller rents formalization (|S|=625,632)

├── Scripts/

│   ├── monopoly_solver.py           # Sparse policy iteration, exact solver & benchmarks

│   ├── real_world_monopoly_solver.py

│   ├── real_world_28cell_10x_solver.py

│   └── render_28cell_10x_video.py

├── Figures/

│   ├── worked_example_policy_and_values.png

│   ├── larger_board_analysis.png

│   ├── real_world_28cell_monopoly.png

│   ├── real_world_28cell_10x_monopoly.png

│   └── real_world_28cell_10x_optimal_game.mp4

├── Proofs.md                        # Natural language proofs for all formal theorems

└── README.md                        # Module documentation

### Module Integration and Verification

To import the verified modules into a root Lean 4 project, include the following directives in `MathCS.lean`:

`import MathCS.ChoosingNumberOFDicesINMonopolyFinalState.ProblemStatement`

```
import MathCS.ChoosingNumberOFDicesINMonopolyFinalState.ContractionAndOpt
import MathCS.ChoosingNumberOFDicesINMonopolyFinalState.Algorithm
import MathCS.ChoosingNumberOFDicesINMonopolyFinalState.WorkedExample
import MathCS.ChoosingNumberOFDicesINMonopolyFinalState.RealWorld28Cell
```

### Build and Execution Commands

Verify all formal Lean 4 proofs:

`lake build MathCS.ChoosingNumberOFDicesINMonopolyFinalState`



Execute the solver, run numerical verifications, and regenerate visual plots:

`python3 MathCS/ChoosingNumberOFDicesINMonopolyFinalState/Scripts/monopoly_solver.py \`

```
--figures MathCS/ChoosingNumberOFDicesINMonopolyFinalState/Figures
```


