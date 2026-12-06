# Finding a Random Particle on the Integer Line (`MathCS.FindingRandomParticle`)

Formalization of the **1D Discrete Linear Search Problem** (finding a hidden particle with a known finite discrete distribution on $\mathbb{Z}$) in Lean 4 (v4.36.0, Mathlib v4.36.0, `autoImplicit = false`):

A particle is hidden in an integer cell $X \in [a, b]$ according to a known finite discrete probability distribution $D : \mathrm{DiscreteDist}(a, b)$. A searcher starts at position $0$, can only observe its current cell, and moves by unit steps ($\pm 1$) to find the particle. What sequence of turning points minimizes the expected discovery time $\mathbb{E}[T]$?

**Answer**: A backward dynamic programming algorithm over explored intervals $[l, r]$ and current endpoint side $\in {\mathrm{left}, \mathrm{right}}$ computes the exact minimum expected search time in $O((R - L)^2)$ time and extracts an optimal zigzag turning-point sequence $[t_1, \dots, t_{k-1}]$ (with full waypoints $[t_1, \dots, t_k]$).

For complete natural-language mathematical proofs, Bellman derivation, and complexity analysis, see `Proofs.md`.

## Summary of Main Results

| **Result** | **Lean Theorem / Definition** | **Status** |
| --- | --- | --- |
| General discrete finite distribution on `(a, b) : ℤ × ℤ` | `FindingRandomParticle.DiscreteDist` | Formalized (handles both $0 \in [a, b]$ and $0 \notin [a, b]$) |
| Exact computable Bellman DP & turning-point extractor | `dpVal`, `dpWaypoints`, `dpTurningPoints` | Computable over `ℚ` |
| Bottom-up $O(n^2)$ tabular DP solver | `FindingRandomParticle.dpTableSolve` | Computable in $O((R - L)^2)$ time |
| Endpoint triangle inequality | `dpValState_right_le`, `dpValState_left_le` | Proved unconditionally (zero `sorry`, zero axioms) |
| Universal Bellman lower bound over **all** covering walks | `FindingRandomParticle.dpVal_le_expectedTime` | Proved unconditionally (zero `sorry`, zero axioms) |
| Exact coverage & expected time of `dpWalk` | `dpWalk_covers`, `expectedTime_dpWalk_eq_dpVal` | Proved unconditionally (zero `sorry`, zero axioms) |
| Exact equivalence with zigzag turning-point walk | `walkFromWaypoints_dpWaypoints_eq_dpWalk` | Proved unconditionally (zero `sorry`, zero axioms) |
| Global optimality of the DP zigzag turning-point strategy | `FindingRandomParticle.dpWaypoints_isOptimal` | Proved unconditionally (zero `sorry`, zero axioms) |
| Verified benchmark examples (0, 1, 2, and 3 reversals) | `uniform3_optimal`, `geometric9_optimal`, `asymmetric_optimal`, `oneSided_optimal` | Kernel-checked via `decide` (zero `sorry`) |

## Featured Multi-Turn Zigzag Example (`geometric9Dist` on `[-4, 4]`)

With symmetric geometrically decaying probabilities $p(\pm 1) = \frac{32}{86}$, $p(\pm 2) = \frac{8}{86}$, $p(\pm 3) = \frac{2}{86}$, $p(\pm 4) = \frac{1}{86}$, $p(0) = 0$:

- **Naive 1-turn sweep** `[-4, 4]`: $\mathbb{E}[T] = \frac{230}{43} \approx 5.3488$
- **2-turn strategy** `[-1, 4, -4]`: $\mathbb{E}[T] = \frac{156}{43} \approx 3.6279$
- **DP optimal 3-turn zigzag** (waypoints `[-1, 2, -4, 4]`, turning points `[-1, 2, -4]`): $$\mathbb{E}[T] = \frac{152}{43} \approx 3.5349$$

## Directory Structure

`MathCS/FindingRandomParticle/`

├── ProblemStatement.lean     # DiscreteDist (a, b), Step, positions, Covers, hitTime, expectedTime, walkFromWaypoints

├── DynamicProgramming.lean   # Bellman DP (dpVal, dpWalk, dpWaypoints, dpTurningPoints) and O(n²) dpTableSolve

├── Optimality.lean           # Triangle inequality, potential lower bound, exact achievability, dpWaypoints_isOptimal

├── Examples.lean             # 5 kernel-verified distributions (uniform, geometric 3-turn zigzag, asymmetric, one-sided)

├── Proofs.md                 # Complete natural-language mathematical proofs and benchmark table

└── README.md                 # Project overview and build instructions



## Building Locally

1. Add the imports to `MathCS.lean`:

`import MathCS.FindingRandomParticle.ProblemStatement`

```
import MathCS.FindingRandomParticle.DynamicProgramming
import MathCS.FindingRandomParticle.Optimality
import MathCS.FindingRandomParticle.Examples
```



1. From the `MathCS/` project root (with Lean v4.36.0 configured via `lean-toolchain`), run:

`lake build MathCS.FindingRandomParticle`



## References

- A. Beck, *"On the Linear Search Problem"*, Israel Journal of Mathematics 2: 221–228 (1964).
- S. Gal, *Search Games*, Academic Press (1980).
- S. Alpern and S. Gal, *The Theory of Search Games and Rendezvous*, Kluwer Academic Publishers (2003).
- R. Ahlswede and I. Wegener, *Search Problems*, Wiley (1987).
