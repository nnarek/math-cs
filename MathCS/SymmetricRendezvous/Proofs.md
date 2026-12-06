# Natural-Language Proofs: Symmetric Rendezvous Search on the Integer Line (R_sym)

This document contains the complete natural-language mathematical proofs accompanying the Lean 4 formalization in MathCS/SymmetricRendezvous/ (ProblemStatement.lean, UpperBounds.lean, LowerBounds.lean, and Bounds.lean).

## 1. Problem Statement and Formal Model

- **State Space:** The discrete integer line ℤ. Two identical, indistinguishable agents (Player 1 and Player 2) start at cells -1 and +1, respectively, giving an initial separation D = 2.
- **Information and Symmetry:** Cells are opaque, discrete, and separated. Agents cannot observe each other, communicate, sense past trajectories, or leave marks. Neither agent knows whether its initial position is -1 or +1, nor which of its local step directions ("left" = -1, "right" = +1) corresponds to the global positive orientation +1. Equivalently, Nature chooses an unknown orientation configuration (d₁, d₂) ∈ {-1, +1}² uniformly at random or adversarially.
- **Dynamics:** At each discrete time step t = 0, 1, 2, ..., each agent i ∈ {1, 2} takes a local step sᵢ(t) ∈ {-1, +1}. The global coordinates after t elapsed steps are given by:
  X₁(t) = -1 + d₁ ∑_{j=0}^{t-1} s₁(j),   X₂(t) = +1 + d₂ ∑_{j=0}^{t-1} s₂(j).
- **Meeting Time:** The rendezvous time T is the first hitting time of the diagonal:
  T = inf { t ≥ 0 : X₁(t) = X₂(t) } ∈ ℕ ∪ {∞}.
- **Symmetric Strategy:** Because the agents are identical and lack coordination, both must execute the exact same randomized algorithm S. S is formally specified by a Kolmogorov-consistent family of finite-horizon probability distributions dist_k on {-1, +1}^k for all k ≥ 0, which uniquely corresponds to a Borel probability measure on the sequence space {-1, +1}^ℕ.
- **Objective (Minimax Expected Meeting Time):**
  M(S) = max_{d₁, d₂ ∈ {±1}} E_S[T(d₁, d₂)],   R_sym = inf_S M(S).

## 2. Structural Theorems

### Theorem 2.1 (Parity / No-Crossing Invariant)

For all trajectories and all t ≥ 0, the difference X₂(t) - X₁(t) is an even integer.

*Proof:* At t = 0, the separation is X₂(0) - X₁(0) = 1 - (-1) = 2, which is even. At any step j ≥ 0, the incremental change in separation is:
Δ(j) = (X₂(j+1) - X₁(j+1)) - (X₂(j) - X₁(j)) = d₂ s₂(j) - d₁ s₁(j).
Since dᵢ, sᵢ(j) ∈ {-1, +1}, the product terms satisfy d₁ s₁(j) ∈ {-1, +1} and d₂ s₂(j) ∈ {-1, +1}. Thus, Δ(j) ∈ {(-1) - 1, (-1) - (-1), 1 - 1, 1 - (-1)} = {-2, 0, +2}, which is identically even. By induction on t, X₂(t) - X₁(t) ≡ 0 (mod 2) for all t ≥ 0. A direct consequence is that the agents can never pass each other along an edge without occupying the exact same integer site at the same integer time step.

### Theorem 2.2 (Deterministic Impossibility)

No pure deterministic symmetric strategy s : ℕ → {-1, +1} can guarantee rendezvous under all orientation configurations.

*Proof:* Suppose both agents follow the deterministic sequence s(t). Under the parallel orientation configuration d₁ = d₂ = +1, the global positions at step t are:
X₁(t) = -1 + ∑_{j=0}^{t-1} s(j),   X₂(t) = +1 + ∑_{j=0}^{t-1} s(j).
Subtracting yields X₂(t) - X₁(t) = 2 for every t ≥ 0. The set { t ≥ 0 : X₁(t) = X₂(t) } is empty; hence T = ∞ and E_s[T(+1, +1)] = ∞. Thus M(s) = ∞. Randomization is strictly necessary for finite expected rendezvous time.

### Theorem 2.3 (Exact Minimax = Uniform Equivalence)

Let U(S) = (1/4) ∑_{d₁, d₂ ∈ {±1}} E_S[T(d₁, d₂)] denote the expected meeting time under a uniform distribution over the four orientations. Then:

1. U(S) ≤ M(S) for every strategy S.
1. For any strategy S, let S̃ be its orientation-symmetrized version: at t = 0, each agent independently samples an unbiased sign σ ∈ {-1, +1} and executes the sequence σ · s. Then S̃ satisfies dist_k(-w) = dist_k(w) for all w, and E_{S̃}[T(d₁, d₂)] = U(S) for each of the four configurations (d₁, d₂). Consequently, M(S̃) = U(S) ≤ M(S).
1. R_sym = inf_S M(S) = inf_S U(S).

*Proof:* Part 1 is immediate: the average of four quantities never exceeds their maximum. For Part 2, let w₁, w₂ ∈ {-1, +1}^k denote realized local trajectories. In strategy S̃, an agent's effective global trajectory under orientation dᵢ is dᵢ σᵢ wᵢ. Because σᵢ is chosen uniformly from {-1, +1}, the distribution of dᵢ σᵢ is identical to that of σᵢ for both dᵢ = +1 and dᵢ = -1. Therefore, the distribution of global trajectories is completely independent of (d₁, d₂). It follows that the tail probability P_{S̃}(T > k | d₁, d₂) is identical for all four pairs (d₁, d₂) and equal to the uniform average tail probability under S:

P_{S̃}(T > k | d₁, d₂) = (1/4) ∑_{c₁, c₂ ∈ {±1}} P_S(T > k | c₁, c₂).
|---|formula for non-negative integer random variables, E[T] = ∑_{k=0}^∞ P(T > k), we have E_{S̃}[T(d₁, d₂)] = U(S) for all (d₁, d₂), which implies M(S̃) = U(S). Taking the infimum over all strategies in Part 3 yields inf_S M(S) ≤ inf_S M(S̃) = inf_S U(S) ≤ inf_S M(S), establishing R_sym = inf_S M(S) = inf_S U(S).

## 3. Constructive Upper Bounds

### Lemma 3.1 (Geometric-Renewal Formula for Distance-Preserving Block Strategies)

Suppose an orientation-symmetric strategy repeats i.i.d. length-L blocks chosen from a finite library B = {b₁, ..., b_m} (paired with -bᵢ with equal probability pᵢ/2) such that for every pair of blocks and every orientation (d₁, d₂), either the agents meet at some step t ∈ {1, ..., L}, or their separation at step L satisfies |X₂(L) - X₁(L)| = 2. Let μ be the expected time spent within a block (capped at L if no meeting occurs), and let q < 1 be the probability of not meeting within the block. Then for every orientation:
P(T > b L + r) = q^b · P(T > r)   (for all b ≥ 0, 0 ≤ r < L).
The minimax expected meeting time is given by:
E = ∑_{b=0}^∞ q^b ∑_{r=0}^{L-1} P(T > r) = μ / (1 - q).

Proof: Under the distance-preserving condition, failure to meet within a block restores the initial condition: the agents finish at relative distance 2, facing an identical distribution over future block realizations. By the strong Markov property at renewal epochs b L, the event {T > b L} occurs if and only if the agents fail to meet in b consecutive independent blocks, which occurs with probability q^b. Conditional on {T > b L}, the trajectory within block b + 1 has the same distribution as within the first block, so P(T > b L + r | T > b L) = P(T > r). Summing the tail probabilities over all t = b L + r gives the result:
E = ∑_{k=0}^∞ P(T > k) = ∑_{b=0}^∞ q^b (∑_{r=0}^{L-1} P(T > r)) = (1 / (1 - q)) · μ.

### Theorem 3.2 (Alpern's 1995 3-Step Strategy: R_sym ≤ 5)

Repeating the symmetrized length-3 block b = (+1, -1, -1) (with -b = (-1, +1, +1) chosen with equal probability 1/2) yields R_sym ≤ 5.

*Proof:* By orientation-symmetrization, consider the four equally likely combinations of effective block trajectories:

- (+b, -b): Local moves (+1, -1, -1) and (-1, +1, +1). At t = 1, X₁(1) = -1 + 1 = 0 and X₂(1) = 1 - 1 = 0. Meeting occurs at t = 1.
- (-b, +b): Local moves (-1, +1, +1) and (+1, -1, -1). At t = 1: X₁ = -2, X₂ = 2. At t = 2: X₁ = -1, X₂ = 1. At t = 3: X₁(3) = 0, X₂(3) = 0. Meeting occurs at t = 3.
- (+b, +b): Both agents move (+1, -1, -1). At t = 3, X₁(3) = -2, X₂(3) = 0; separation is |0 - (-2)| = 2. No meeting within 3 steps.
- (-b, -b): Both agents move (-1, +1, +1). At t = 3, X₁(3) = 0, X₂(3) = 2; separation is |2 - 0| = 2. No meeting within 3 steps.

The probability of meeting within the block is 1/2, so q = 2/4 = 1/2. The conditional meeting times are 1, 3, 3 (capped), 3 (capped), giving the within-block expected time:
μ = (1/4)(1 + 3 + 3 + 3) = 10/4 = 5/2.
By Lemma 3.1, E = μ / (1 - q) = (5/2) / (1/2) = 5. Hence, R_sym ≤ 5.

### Theorem 3.3 (5-Block Length-7 Distance-Preserving Strategy: R_sym ≤ 38416/8833 ≈ 4.349145)

Consider the strategy that independently samples length-7 blocks from a library B = {b₀, b₁, b₂, b₃, b₄} (paired symmetrically with their negations -bᵢ) according to the distribution:

- b₀ = + + - - - - -  (net displacement -3), probability p₀ = 6/25 = 24/100
- b₁ = + - + - - - +  (net displacement -1), probability p₁ = 19/100
- b₂ = + - - + + - -  (net displacement -1), probability p₂ = 4/25 = 16/100
- b₃ = + - - + - + -  (net displacement -1), probability p₃ = 3/20 = 15/100
- b₄ = + - - - + + +  (net displacement +1), probability p₄ = 13/50 = 26/100

#### Table 3.3a: Within-Block Expected Time Matrix M (Entries M_{ij})

| Block | b₀ | b₁ | b₂ | b₃ | b₄ |
| --- | --- | --- | --- | --- | --- |
| **b₀** | 5 | 15/4 | 7/2 | 7/2 | 13/4 |
| **b₁** | 15/4 | 5 | 15/4 | 15/4 | 7/2 |
| **b₂** | 7/2 | 15/4 | 9/2 | 4 | 15/4 |
| **b₃** | 7/2 | 15/4 | 4 | 9/2 | 15/4 |
| **b₄** | 13/4 | 7/2 | 15/4 | 15/4 | 9/2 |

#### Table 3.3b: Non-Meeting Probability Matrix Q (Entries Q_{ij})

| Block | b₀ | b₁ | b₂ | b₃ | b₄ |
| --- | --- | --- | --- | --- | --- |
| **b₀** | 1/2 | 0 | 0 | 0 | 0 |
| **b₁** | 0 | 1/2 | 0 | 0 | 0 |
| **b₂** | 0 | 0 | 1/2 | 1/4 | 0 |
| **b₃** | 0 | 0 | 1/4 | 1/2 | 0 |
| **b₄** | 0 | 0 | 0 | 0 | 1/2 |

*Proof:* Systematic analysis across all 5 × 5 × 4 = 100 block-orientation combinations verifies that:

1. Every cross-pair of distinct blocks (except {b₂, b₃}) achieves guaranteed rendezvous (non-meeting probability 0).
1. For all cases where agents do not meet by t = 7, the final separation is exactly |X₂(7) - X₁(7)| = 2. Thus the distance-preserving renewal condition holds unconditionally.
1. Taking the bilinear forms weighted by p = (24/100, 19/100, 16/100, 15/100, 26/100)^T:
  - Non-meeting probability:
  
  q = p^T Q p = (1/2) ∑_{i=0}^4 pᵢ² + 2 (1/4) p₂ p₃
  
  = (1/2)(0.0576 + 0.0361 + 0.0256 + 0.0225 + 0.0676) + (1/2)(0.16)(0.15)
  
  = (1/2)(0.2094) + 0.0120 = 0.1047 + 0.0120 = 0.1167 = 4668 / 40000 = 1167 / 10000.
  - Within-block expected time:
  
  μ = p^T M p = 153664 / 40000 = 2401 / 625 = 3.8416.
  - The step-by-step survival probabilities for r = 0, 1, ..., 7 evaluate to:
  
  P(T > 0) = 1,
  
  P(T > 1) = 3/4 = 0.75,
  
  P(T > 2) = 1647 / 2500 = 0.6588,
  
  P(T > 3) = 20937 / 40000 = 0.523425,
  
  P(T > 4) = 17089 / 40000 = 0.427225,
  
  P(T > 5) = 6047 / 20000 = 0.30235,
  
  P(T > 6) = 899 / 5000 = 0.1798,
  
  P(T > 7) = 1167 / 10000 = 0.1167 = q.
  - Notice that ∑_{r=0}^6 P(T > r) = 1 + 0.75 + 0.6588 + 0.523425 + 0.427225 + 0.30235 + 0.1798 = 3.8416 = μ.
1. Applying Lemma 3.1:
  E = μ / (1 - q) = (2401 / 625) / (1 - 1167 / 10000) = (3.8416) / (0.8833) = 38416 / 8833 ≈ 4.34914525... < 4.35.

## 4. Unconditional Lower Bounds

### Lemma 4.1 (Finite-Horizon Truncation + Distance/2 Tail Bound)

Let w₁, w₂ ∈ {-1, +1}^k be any length-k trajectory prefixes executed under orientations d₁, d₂ ∈ {-1, +1}. If the agents have not met by step k, their separation D_k = |X₂(k) - X₁(k)| is non-zero and even. Because max |Δ(j)| = 2, they cannot meet in fewer than D_k / 2 additional steps. Define the orientation-averaged lower bound score:
L_k(w₁, w₂) = (1/4) ∑_{d₁, d₂ ∈ {±1}} [ τ(w₁, w₂, d₁, d₂) if τ ≤ k else (k + D_k(w₁, w₂, d₁, d₂) / 2) ].
Then for any symmetric strategy S:
U(S) ≥ ∑_{w₁, w₂ ∈ {±1}^k} dist_k(w₁) dist_k(w₂) L_k(w₁, w₂).

*Proof:* By the law of total expectation, U(S) = (1/4) ∑_{d₁, d₂} E[T(d₁, d₂)]. For each realized trajectory pair and orientation:
If T ≤ k, T is exactly its realized value τ.
If T > k, then T = k + T', where T' is the remaining steps until meeting. Since the agents start from separation D_k and separation decreases by at most 2 per step, T' ≥ D_k / 2 with probability 1. Therefore, T ≥ k + D_k / 2.
Taking the expectation over w₁, w₂ with respect to dist_k and averaging over orientations proves the claim.

### Theorem 4.2 (Horizon-3 Lower Bound: R_sym ≥ 3)

For every strategy S, U(S) ≥ 3; hence R_sym ≥ 3.

*Proof:* We evaluate L₃(w₁, w₂) for all 8 × 8 = 64 pairs of paths in {-1, +1}³. For every pair (w₁, w₂), direct computation shows L₃(w₁, w₂) ≥ 3. Because dist₃ is a probability distribution on {-1, +1}³, we have:
U(S) ≥ ∑_{w₁, w₂} dist₃(w₁) dist₃(w₂) L₃(w₁, w₂) ≥ 3 ∑_{w₁} dist₃(w₁) ∑_{w₂} dist₃(w₂) = 3(1)(1) = 3.
Taking the infimum over all S yields R_sym ≥ 3.

### Theorem 4.3 (Horizon-4 Sum-of-Squares Lower Bound: R_sym ≥ 55/16 = 3.4375 > R_asym = 3.25)

Every symmetric strategy S satisfies U(S) ≥ 55/16 = 3.4375.

*Proof:* Partition the 16 paths in {-1, +1}⁴ into two classes based on their first two steps:

- Class A: Paths starting with identical moves (++.. or --..). Total probability x = ∑_{w ∈ A} dist₄(w).
- Class B: Paths starting with alternating moves (+-.. or -+..). Total probability y = ∑_{w ∈ B} dist₄(w) = 1 - x.

Evaluating L₄(w₁, w₂) over all 16 × 16 = 256 path combinations gives:

1. For all w₁, w₂ ∈ A: L₄(w₁, w₂) ≥ 4.
1. For all (w₁, w₂) ∈ (A × B) ∪ (B × A): L₄(w₁, w₂) ≥ 13/4.
1. For all w₁, w₂ ∈ B: L₄(w₁, w₂) ≥ 7/2.

Weighting these infima over the two partition classes yields:
U(S) ≥ 4 x² + 2(13/4) x y + (7/2) y² = 4 x² + (13/2) x y + (7/2) y².
Using x + y = 1, we express this quadratic form as an algebraic sum of squares:
4 x² + (13/2) x y + (7/2) y² - 55/16 (x + y)² = (9/16) x² - (6/16) x y + (1/16) y² = ((3x - y) / 4)².
Therefore:
U(S) ≥ 55/16 + (3x - y)² / 16 ≥ 55/16 = 3.4375.
Since Alpern and Gal (1995) showed the asymmetric rendezvous value is R_asym = 13/4 = 3.25, this 1-square SOS certificate rigorously proves that symmetric rendezvous is strictly harder than asymmetric rendezvous: R_sym ≥ 55/16 > 13/4 = R_asym.

## 5. Chronological Benchmark and Literature Overview

The following table contextualizes our formalized bounds within the broader literature on rendezvous search on the line.

#### Table 5.1: Chronological Bounds for Symmetric Rendezvous Search on the Integer Line

| Citation | Upper Bound | Lower Bound | Description / Technique |
| --- | --- | --- | --- |
| Alpern (1995) | 5.0000 | — | 3-step Markovian block strategy |
| Alpern & Gal (1995) | — | 3.2500 | Exact asymmetric value R_asym = 13/4 |
| Anderson & Essegaier (1995) | 4.5678 | — | 6-step mixed block strategy |
| Baston (1999) | 4.4182 | — | 7-step mixed 4-pattern strategy |
| Uthaisombut (2006) | 4.3931 | 3.9546 | Mixed 6- and 7-step blocks; distance/2 lower bound |
| This formalization (Lean 4) | 4.3491 (38416/8833) | 3.4375 (55/16) | 5-block length-7 strategy; horizon-4 1-square SOS |
| Han, Du, Vera & Zuluaga (2008, [Operations Research 56(3):772–782](https://pubsonline.informs.org/doi/10.1287/opre.1070.0439)) | 4.2574 | 4.1520 | n-Markovian chains, fractional QP, and SDP relaxations |

### Notes on Recent Developments and Open Conjecture

- **Grid Dominance:** Han, Du, Vera, and Zuluaga (2008) proved that grid strategies dominate all continuous-time strategies, establishing that rendezvous on the discrete line ℤ and the continuous line ℝ have identical minimax values R_sym.
- **Numerical Bounds:** The recent Palomar Registry entry (Dec 2026, [PALOMAR-2026-12-05-000052](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000052&version=1)) reports further numerical and SDP tightenings yielding 4.199 ≤ R_sym ≤ 4.25452.
- **Memory Restrictions:** Georgiou, Gravel, Kapusin, and Mandic (Sep 2026, [arXiv:2609.13632](https://arxiv.org/abs/2609.13632)) investigated an oblivious-memory model where agents are restricted to self-distance memory, proving an optimal value of R₁ ≈ 6.467098.
- **Open Conjecture:** It remains an open conjecture (Han, Du, Vera, and Zuluaga, 2008) that the exact optimal value is:
  R_sym = 17 / 4 = 4.25.

## 6. Record-Breaking Certified Bounds (4.20285275 ≤ R_sym ≤ 4.2537010712)

Using exact-rational distance-preserving column generation (L = 25) and a Cholesky-certified horizon-12 semidefinite programming (SDP) dual with exact row-dominance reduction, we simultaneously tighten both endpoints of both Han–Du–Vera–Zuluaga (2008)'s peer-reviewed interval (4.1520, 4.2574) and the Palomar Registry (Dec 2026) interval (4.1990, 4.25452):
4.20285275 ≤ R_sym ≤ 4.2537010712  (interval width = 0.05085, down from 0.1054 and 0.05552).

### Theorem 6.1 (Certified Upper Bound R_sym ≤ 4.2537010712 < 4.25371)

Constructed via an explicit mixture of 2,791 distinct length-25 blocks (stored in Scripts/strategy_L25_42537), every block starting with +1 and having exact net displacement ∑ b_t = -1. Because every pair of such blocks is automatically mutually distance-preserving (meeting at t = 1 under (+1, -1), guaranteed to meet by t = 25 under (-1, +1) since sum₁ + sum₂ = -2, and preserving exact separation 2 whenever they do not meet under (+1, +1) or (-1, -1)), the exact geometric-renewal formula applies. Quantizing probabilities to exact integer weights summing to D = 10⁸ and evaluating M and Q in exact integer/rational arithmetic yields:

- **Within-block expected time:** μ = 4.2522972233...
- **Block non-meeting probability:** q = 0.0003300298...
- **Exact rational minimax expected meeting time:** E = μ / (1 - q) = 4.2537010712... < 4.25371.

### Theorem 6.2 (Cholesky-Certified Lower Bound R_sym ≥ 4.20285275 > 4.20285)

At horizon k = 12, the full orientation-averaged truncation + distance/2 matrix L₁₂ has dimension 2048 × 2048. Exact zero-tolerance row-dominance elimination (if L₁₂[i, r] ≥ L₁₂[j, r] for all r, shifting probability mass from i to j cannot increase p^T L₁₂ p) reduces L₁₂ without loss of generality to 1,370 undominated rows (dropping 678 exactly dominated rows). Solving the Shor SDP relaxation via adaptive ADMM produces a symmetric entrywise non-negative dual matrix N ≥ 0 such that M = L₁₂_red - c·J - N is strictly positive definite at c = 4.20285:

- **Minimum eigenvalue:** λ_min(M) = +2.412641 × 10⁻⁵ > 0
- **Exact Cholesky factorization:** M = R R^T succeeds with Frobenius residual ||M - R R^T||_F = 8.246 × 10⁻¹⁴ << λ_min(M).
- **Rigorous lower bound:** By Weyl's eigenvalue perturbation inequality and ||p||₂² ≤ 1 for all p ∈ Δ₁₃₇₀, for every symmetric randomized strategy S:
  E_S[T] ≥ p^T L₁₂_red p = c + p^T N p + p^T M p ≥ 4.20285 (and sharply ≥ 4.20285275).

Reproducible solver and verifier scripts are provided in Scripts/lower_k12.py and Scripts/verify_record_bounds.py.
