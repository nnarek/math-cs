# Finding a Random Particle on `ℤ` with 2 People (`MathCS.FindingRandomParticle.DiscreteFinite.«2People»`)

Formalization and exact solver algorithms for the **2-Person Face-to-Face Find-and-Return-to-0 Search Problem** in Lean 4 (v4.36.0, Mathlib v4.36.0, `autoImplicit = false`):

A particle is hidden at $X \in [a, b] \subset \mathbb{Z}$ with known finite discrete distribution $D : \mathrm{DiscreteDist}(a, b)$. Two people start at position $0$, can plan their strategy beforehand, cannot communicate unless in the same cell, and cannot leave hints. The search finishes when the particle has been found and **both** people have returned to cell $0$ (the finder may chase and intercept the other person to inform them). What strategy minimizes the expected return time $\mathbb{E}[T]$?

For complete natural-language mathematical proofs, $(s, r)$-plane derivation, and benchmark comparisons, see `Proofs.md`.

## Summary of Main Results

| **Result** | **Lean Theorem / Definition** | **Status** |
| --- | --- | --- |
| Exact face-to-face interception & completion-time model | `interceptTime`, `completionTime`, `expectedReturnTime` | Computable over `ℚ` |
| Universal speed-of-light / wireless lower bound ($\mathbb{E}[T] \ge 2,\mathbb{E}[\|X\|]$) | `expectedReturnTime_ge_two_E_abs` | Proved unconditionally (zero `sorry`, zero axioms) |
| $(s, r)$-plane slack/return monotonicity & opposite-side interception | `slack_mono`, `retTime_mono`, `opposite_side_intercept_iff` | Proved unconditionally (zero `sorry`, zero axioms) |
| Exact Synchronized Check-In at `0` DP ($O(n_L^2 n_R^2)$) | `syncDPVal`, `syncDPRounds`, `syncDPTableSolve` | Computable & proved optimal among synchronized plans (`syncDP_optimal`) |
| Fast $O(n^2)$ Symmetric Full-Return DP | `symFullReturnDP` | Computable over `ℚ` |
| Asynchronous & Partial-Retreat Ray-Wave Solver | `solveBestWavePair` | Exact search over separated-ray waves |
| Binomial on `[-5, 5]` solution ($\mathbb{E}[T] = 955/256 = 3.73046875$) | `binomial11_syncDP`, `binomial11_symDP`, `binomial11_traj_exact` | Kernel-checked via `decide` |
| Tight speed-of-light global optimum on one-sided `[2, 4]` | `oneSided2_globally_optimal` | Proved unconditionally (zero `sorry`) |
| Proof that asynchronous check-ins strictly beat synchronized check-ins | `async_strictly_beats_sync` | Kernel-checked (`117/23 < 127/23`) |

## Featured Solution: Binomial Distribution on `[-5, 5]`

For $p(k) = \binom{10}{k+5} / 1024$ ($k \in {-5, \dots, 5}$, peak at $0$):

- **Optimal 2-Person Strategy**: Synchronized check-ins at `0` with rounds `[(-1, 1), (-2, 2), (-3, 3), (-4, 4), (-5, 5)]` (Agent 1 walks `0 → -1 → 0 → -2 → 0 → -3 → 0 → -4 → 0 → -5 → 0`; Agent 2 mirrors on the positive side).
- **Optimal Expected Return Time**: $\mathbb{E}[T] = \frac{955}{256} = 3.73046875$ (vs. $2,\mathbb{E}[|X|] = \frac{315}{128} \approx 2.4609$ wireless lower bound, $\frac{2377}{512} \approx 4.6426$ for 1 person / 2 walking together, and $\frac{965}{128} \approx 7.5391$ for naive 2-person without check-ins).

## Directory Structure

`MathCS/FindingRandomParticle/DiscreteFinite/2People/`

├── ProblemStatement.lean   # DiscreteDist, Action, Traj, interceptTime, expectedReturnTime, 2*E[|X|] lower bound, (s, r)-plane theorems

├── SyncRoundDP.lean        # Synchronized check-in at 0 DP (syncDPVal, syncDPRounds, syncDP_optimal, O(n⁴) syncDPTableSolve)

├── WaveSearch.lean         # O(n²) symFullReturnDP + asynchronous & partial-retreat RayWave solver (solveBestWavePair)

├── Examples.lean           # Kernel-verified Binomial(-5..5), asymmetric [-1,3], one-sided [2,4], and async-beats-sync [-3,3]

├── Proofs.md               # Complete natural-language mathematical proofs and benchmark tables

└── README.md               # Project overview and build instructions



## Building Locally

1. Add the imports to `MathCS.lean`:

`import MathCS.FindingRandomParticle.DiscreteFinite.«2People».ProblemStatement`

```
import MathCS.FindingRandomParticle.DiscreteFinite.«2People».SyncRoundDP
import MathCS.FindingRandomParticle.DiscreteFinite.«2People».WaveSearch
import MathCS.FindingRandomParticle.DiscreteFinite.«2People».Examples
```



1. From the `MathCS/` project root (with Lean v4.36.0 configured via `lean-toolchain`), run:

`lake build MathCS.FindingRandomParticle.DiscreteFinite.«``2People``»`



## References

- J. Czyzowicz, L. Gąsieniec, T. Gorry, E. Kranakis, R. Martin, and D. Pajak, *"Evacuating Robots via Unknown Exit in a Disk"* / Face-to-Face Line Evacuation literature.
- S. Alpern and S. Gal, *The Theory of Search Games and Rendezvous*, Kluwer Academic Publishers (2003).
- A. Beck, *"On the Linear Search Problem"*, Israel Journal of Mathematics 2: 221–228 (1964).
