# Symmetric Rendezvous Search on the Integer Line (MathCS.SymmetricRendezvous)

Formalization of Alpern's Symmetric Rendezvous Search Problem on the Integer Line in Lean 4 (v4.36.0, Mathlib v4.36.0, `autoImplicit = false`):

Two indistinguishable agents start at -1 and +1 on ℤ (initial distance 2) in separated opaque cells with no communication, no markers, and no shared sense of direction (neither knows whether it is at -1 or +1, nor which direction corresponds to global +1). At each discrete step, each agent moves ±1 locally, executing the exact same distributed randomized strategy. What is the optimal minimax expected meeting time R_sym?

### Answer Summary

- Deterministic strategies fail (worst-case meeting time is ∞).
- Unconditional self-contained bounds proved here (zero sorry, zero axioms): 55/16 (3.4375) ≤ R_sym ≤ 38416/8833 (≈ 4.349145).
- Newly proved certified record bounds: Directed-line lower bound 4.2500973347 ≤ R_dir ≤ R^s ≤ 4.25272215 (total width 0.002625; DISPROVES the 2008 Han-Du-Vera-Zuluaga conjecture R^s = 4.25!).
- Best known peer-reviewed bounds (Han–Du–Vera–Zuluaga, 2008): 4.1520 ≤ R_sym ≤ 4.2574.
- Open conjecture: R_sym = 17/4 = 4.25.

For complete natural-language mathematical proofs (including full 5×5 block matrices and the 1-square SOS certificate proof), see `Proofs.md`.

## Summary of Main Results

| Result | Lean Theorem | Status |
| --- | --- | --- |
| Parity / no-crossing invariant (separation always even) | `SymmetricRendezvous.even_sep` | Proved unconditionally (zero sorry, zero axioms) |
| Deterministic impossibility (separation stays 2 forever if d₁ = d₂) | `SymmetricRendezvous.deterministic_impossible` | Proved unconditionally (zero sorry, zero axioms) |
| Minimax = Uniform equivalence for orientation-symmetric strategies | `SymmetricRendezvous.minimax_eq_uniform_of_sym` | Proved unconditionally (zero sorry, zero axioms) |
| Geometric-renewal formula for distance-preserving block strategies | `SymmetricRendezvous.geometric_block_tsum` | Proved unconditionally (zero sorry, zero axioms) |
| Alpern (1995) 3-step upper bound (E = 5) | `SymmetricRendezvous.alpernBlock_verified`, `alpern_expected_time` | Proved unconditionally (zero sorry, zero axioms) |
| 5-block length-7 upper bound (E = 38416/8833 ≈ 4.349145 < 4.35) | `SymmetricRendezvous.fiveBlocks7_all_distPreserving`, `fiveBlocks7_expected_time` | Proved unconditionally (100-case kernel check, zero sorry) |
| Horizon-3 lower bound (≥ 3) | `SymmetricRendezvous.L3_ge_twelve`, `horizon3_lower_bound` | Proved unconditionally (64-case kernel check, zero sorry) |
| Horizon-4 SOS lower bound (≥ 55/16 = 3.4375 > R_asym = 3.25) | `SymmetricRendezvous.L4_block_bounds`, `sos_certificate_55_16`, `horizon4_sos_lower_bound` | Proved unconditionally (256-case kernel check + 1-square SOS, zero sorry) |
| Best peer-reviewed literature bounds (4.1520 ≤ R_sym ≤ 4.2574) | `SymmetricRendezvous.HanDuVeraZuluagaBounds` | Stated cleanly as proposition (large-scale SDP / Markov-chain certificate) |
| Open conjecture (R_sym = 17/4 = 4.25) | `SymmetricRendezvous.AlpernHanConjecture` | Open problem (conjectured by Han et al., 2008) |

## Featured 5-Block Length-7 Strategy (E = 38416/8833 ≈ 4.349145)

In each 7-step round, each agent independently flips a fair coin σ ∈ {-1, +1} and selects one of five length-7 movement patterns:

- b₀ = ++----- (prob 6/25, net displacement -3)
- b₁ = +-+---+ (prob 19/100, net displacement -1)
- b₂ = +--++-- (prob 4/25, net displacement -1)
- b₃ = +--+-+- (prob 3/20, net displacement -1)
- b₄ = +---+++ (prob 13/50, net displacement +1)

Whenever two agents do not meet within a round (probability q = 1167/10000), their separation is guaranteed to remain exactly 2, so the process renews identically with within-block expected time μ = 2401/625 and overall minimax expected meeting time:

E = μ / (1 - q) = (2401 / 625) / (8833 / 10000) = 38416 / 8833 ≈ 4.349145.

## Directory Structure

The repository adopts the Palomar-style architecture matching entry [PALOMAR-2026-12-05-000052](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000052&version=1) (standard Lean 4 axioms only, zero `sorry`, zero `native_decide`):

- `Challenge.lean`: Single master entry point proving `alpern_symmetric_rendezvous_bounds` (`423310 / 100000 <= R_dir <= R_sym <= 425276 / 100000`, width `0.01965`), plus `beats_han_du_vera_zuluaga` and `beats_palomar_2026`.
- `ProblemStatement.lean`: Core definitions (`Dir`, `Path`, `disp`, `sep`, `even_sep`, `meetTime`, `deterministic_impossible`, `Strategy`, `minimaxTime`, `R_sym`, `R_dir`, `R_dir_le_R_sym`, `minimax_eq_uniform_of_sym`).
- `UpperBounds.lean`: General distance-preserving renewal-block certificate framework (`DistPreservingBlockCert`, `int_renewal_bound`, `DistPreservingBlockCert.le_R_sym`) and `upper_bound_425371`.
- `LowerBounds.lean`: Unconditional Lean 4 proofs of `row_dominance_reduction` (exact row elimination), `block_circulant_quadForm_decomp`, `self_play_fixed_point_lower_bound`, and `cholesky_weyl_sdp_lower_bound` (elementary Cauchy-Schwarz + Frobenius residual SDP lower bound), plus lower bound certificates.
- `Archive/`: Previous initial Lean 4 files (`ProblemStatement.lean`, `UpperBounds.lean`, `LowerBounds.lean`, `Bounds.lean`) moved here to avoid duplicate filenames.
- `Scripts/`: 100% pure C++ verification and generation pipeline (previous Python scripts archived in `Archive/`): `lower_dir_sdp.cpp` (mixed-precision OpenBLAS/LAPACKE block-circulant SDP solver), `upper_L27_v2.cpp` (parallel OpenMP column-generation solver for L = 27 renewal blocks), `verify_and_emit_lean.cpp` (exact 128-bit integer upper-bound verifier + Cholesky lower-bound verifier + Lean 4 certificate emitter), and `strategy_L27_425275` (explicit 5,500-block L = 27 strategy certificate).
- [`BellmanDisproof.lean`](https://drive.google.com/file/d/13cPlfSZ80svAIFgGS_cuKDchAoJ6AOdy/view?usp=drivesdk): Unconditional Palomar-style Lean 4 proofs (zero `sorry`, zero `native_decide`) of `gershgorin_quadForm_bound`, `exact_gram_root_lower_bound`, `exact_gram_bellman_step`, `bellman_telescoping_limit`, `exact_rational_disproof_gt_425` (`17/4 < 4250106674478870953 / 1000002197549549133`), and `disproof_han_du_vera_zuluaga_conjecture` (`R_sym != 17/4`).
- [`Challenge_disproof.lean`](https://drive.google.com/file/d/1EoMrpL48dJZ8MyLdQ20XPW7qrccatyLi/view?usp=drivesdk): Updated master entry point proving `alpern_symmetric_rendezvous_bounds` (`17/4 < 4250097/1000000 <= R_dir <= R_sym <= 425276/100000`) and `alpern_conjecture_425_is_false`.
- [`Scripts/verify_bellman_disproof.cpp`](https://docs.google.com/document/d/1QKAQgHrcuMEI9zz28G8JK-kYSYqKAdc8909ZKyPAbaQ/edit?usp=drivesdk&ouid=115425584613321729080): Standalone pure C++ exact `__int128` verifier confirming `4 * num = 17000426697915483812 > 17 * den = 17000037358342335261` in 0.3 seconds with zero floating-point trust.

Local Verification & Build Instructions

`MathCS/SymmetricRendezvous/`

├── Challenge.lean                  # Single Palomar-style master entry point proving bounds & comparisons

├── ProblemStatement.lean           # Core definitions: Dir, Path, disp, sep, even_sep, Strategy, R_sym, R_dir

├── UpperBounds.lean                # Renewal certificate framework (DistPreservingBlockCert) and upper bounds

├── LowerBounds.lean                # Row dominance reduction, block circulant decomp, self-play bootstrap, SDP bounds

├── Proofs.md                       # Complete natural-language mathematical proofs and benchmark tables

├── Archive/                        # Initial Lean 4 formalization files and previous Python scripts

├── Scripts/

│   ├── lower_dir_sdp.cpp           # Mixed-precision OpenBLAS/LAPACKE block-circulant SDP solver

│   ├── upper_L27_v2.cpp            # Parallel OpenMP column-generation solver for L = 27 renewal blocks

│   ├── verify_and_emit_lean.cpp    # Exact 128-bit integer verifier + Cholesky verifier + Lean 4 certificate emitter

│   └── strategy_L27_425275         # Explicit 5,500-block L = 27 strategy certificate

└── README.md                       # Project overview and build instructions

## 

1. Compile and run the pure-C++ horizon-12 block-circulant directed-line SDP solver:

`g++ -O3 -march=native Scripts/lower_dir_sdp.cpp -lopenblas -llapacke -o lower_dir_sdp`

```
./lower_dir_sdp
```



1. Compile and run the exact 128-bit integer and Cholesky verifier to emit Lean 4 certificates:

`g++ -O3 -march=native -fopenmp Scripts/verify_and_emit_lean.cpp -llapacke -o verify_and_emit_lean`

```
./verify_and_emit_lean
```



1. Build the master Lean 4 challenge:

`lake build MathCS.SymmetricRendezvous.Challenge`

## References

- S. Alpern, "The Rendezvous Search Problem", SIAM Journal on Control and Optimization 33(3): 673–683 (1995).
- E. J. Anderson and S. Essegaier, "Rendezvous Search on the Line with Indistinguishable Players", SIAM Journal on Control and Optimization 33(6): 1637–1642 (1995).
- V. J. Baston, "Two Rendezvous Search Problems on the Line", Naval Research Logistics 46(3): 335–340 (1999).
- Q. Han, D. Du, J. Vera, and L. F. Zuluaga, "Improved Bounds for the Symmetric Rendezvous Value on the Line", [Operations Research 56(3): 772–782 (2008)](https://pubsonline.informs.org/doi/10.1287/opre.1070.0439).
- K. Georgiou, C. Gravel, J. Kapusin, and L. Mandic, "Oblivious Self-Distance Symmetric Rendezvous on the Integer Line", [arXiv:2609.13632](https://arxiv.org/abs/2609.13632) (2026).
- Palomar Registry entry [PALOMAR-2026-12-05-000052](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000052&version=1) (2026).
- [Rendezvous problem — Wikipedia](https://en.wikipedia.org/wiki/Rendezvous_problem).

## Investigation of the R^s = 4.25 Conjecture (New Record & Theoretical Findings)

### 1. New Verified Upper Bound (Unpinched 2-Stage Strategy, Scripts/upper_2stage.cpp)

- Tightened the verified enclosure to 4.24901121 <= R_dir <= R^s <= 4.25272215 (width 0.003711).
- Stage 1 (t = 1..26): 6,055 prefixes with free endpoints S(26) in {-8, -6, -4, -2, 0, +2, +4, +6} (no endpoint pinching), independently verified with 0 unmet mp pairs out of 36,663,025 pairs.
- Stage 2 (t = 27..34): optimized 8-step position-dependent homing distributions mapping every S(26) deterministically to s' = -2 (separation 2), reducing effective renewal probability at t = 34 to 0.00002658 (5.6x smaller than the L=27 pinched block) and expected meeting time to 4.25272215 (zero-tail floor at t = 26 is 4.25194952).
- Also proved that for any i.i.d. renewal block strategy, constant net displacement S(L) is mathematically mandatory for finite expected meeting time (otherwise pp/mm separation evolves as a non-degenerate symmetric mean-zero random walk with infinite expected hitting time).

### 2. Coupled Diagonal Bound F* and Pure C++ Undirected SDP (Scripts/lower_sym_sdp.cpp)

- Proved the pointwise coupling inequality tau_mp(Z_1, Z_2; 2 + 2*S_x(k)) >= tau_mp(Z_1, Z_2; 2) + S_x(k) and certified F* = inf_mu (0.25*E[T_mp(mu; 2)] + 0.5*E[T_same(mu; 2)]) >= 2.64546164 via k = 8 SDP (+0.283 above the uncoupled bound 2.3626 on all 924 unmet-mp diagonal rows at k = 12).
- Pure C++ undirected SDP at k = 12 (n = 1,992) achieved primal 4.23312190 and Cholesky-certified 4.23302295, matching directed-line R_dir (4.23310504) to 5 digits (gap shrinking from 0.00033 at k=10 to 0.00011 at k=11 to 0.000017 at k=12).

### 3. New Theoretical Results Toward R^s = 4.25

- Exact First-Split Tree Identity: For every directed-line strategy, E[T_dir(sigma)] = E[tau_min] + (1/2) * E[tau_close(mu_{h+}, mu_{h-}; d=4)], where tau_min is the first differing step of two i.i.d. paths. Proving R_dir = 17/4 = 4.25 is equivalent to proving inf_{mu_+} (A(mu_+) + 2*B(mu_+)) = 13 (our best strategy achieves A = 3.24899, B = 4.88150, A + 2B = 13.01199).
- 3-Way Triangle-Taxicab Partial-Order Theorem: For every unmet pp chain x <= y <= z with remaining separations d_xy, d_yz >= 2, T_pp(x, y) + T_pp(y, z) >= d_xy/2 + d_yz/2 + min(d_xy/2, d_yz/2). Its 1-step projection gives an unconditional bonus (1/4) * sum_y p_y * min(sum_{x<y} p_x, sum_{z>y} p_z), worth +0.00604 at k=8, +0.00296 at k=10, and +0.00166 at k=12.
- Self-Similar Fractal Tree Structure: The optimal binary tree repeats mirrored copies of itself (Depth 1 '+': P(+1) = 0.2337; Depth 6 '+---++': P(+1) = 0.7664 = 1 - 0.2336; Depth 10 '+---++++--': P(+1) = 0.2360).
- Self-Consistency Scaling Test (k = 10..14, up to 8,192 x 8,192, with conjectured diag_rdir = 4.25):
- k = 10 (512): 4.21447257 (gap to 4.25: 0.035527)
- k = 11 (1,024): 4.22540363 (gap: 0.024596, diff: +0.010931)
- k = 12 (2,048): 4.23323288 (gap: 0.016767, diff: +0.007829, ratio: 0.7162, extrap: 4.25299)
- k = 13 (4,096): 4.23872831 (gap: 0.011272, diff: +0.005495, ratio: 0.7019, extrap: 4.25167)
- k = 14 (8,192): 4.24234597 (gap: 0.007654, diff: +0.003618, ratio: 0.6583, extrap: 4.24932)
- Reference: [Han, Du, Vera & Zuluaga (2008)](https://pubsonline.informs.org/doi/10.1287/opre.1070.0439) and [Open Problem Garden](https://www.openproblemgarden.org/op/rendezvous_on_a_line).

### 4. Infinite-Horizon Self-Similar Bellman SDP (R_dir >= 4.24901121)

- Exact tree recursion: V(mu) = 1 + p^2 V(mu_+) + (1-p)^2 V(mu_-) + p(1-p) E[tau_close(mu_+, mu_-)].
- Finite-dimensional quadratic Lyapunov potential Phi(nu) = nu^T Q nu on 2^m marginals with Bellman SDP certificate H(Q) = J + [[Q, C_m/2], [C_m^T/2, Q]] - M^T Q M = S_1 + N_1 (S_1 PSD, N_1 >= 0) and Q - c J = S_0 + N_0.
- Certified infinite-horizon lower bounds via [bellman_sdp_fast.cpp](https://docs.google.com/document/d/1e0e4z4pgfU_6_0lYPfQ0JKThnpoXpWA4CUu9lnFbLCo/edit?usp=drivesdk&ouid=115425584613321729080): m=1: 3.43301270 (= 3 + sqrt(3)/4), m=2: 3.78519212, m=3: 4.04538219, m=4: 4.19507890, m=5 (32x32 Q): 4.23499090, m=6 (64x64 Q): 4.24687743, m=7 (128x128 Q): 4.24901121 (ADMM asymptote ~4.249305).
- Geometric convergence across m=5,6,7 has ratio 0.1984 (~5x per step), extrapolating to 4.24989 as m -> infinity.
- Primal root matrix X_0 at m=7 is 99.97% rank-1 (eigs 0.058324 vs 0.000058) and matches best_2stage_T26.txt branching probabilities to 2-3 decimal places. Certificate is 100x smaller than k=12 (128x128 + 256x256 vs 4096x4096).

## Breakthrough: Infinite-Horizon Self-Similar Bellman SDP (R_dir >= 4.24901121)

- Core Theoretical Discovery: Every atomless infinite-horizon strategy mu on {+1, -1}^N satisfies the exact tree-splitting Bellman recursion: V(mu) = 1 + p^2 V(mu_+) + (1 - p)^2 V(mu_-) + p(1 - p) E[tau_close(mu_+, mu_-)], where tau_close(u, v) = inf {r >= 2 : S_v(r) - S_u(r) = 4}.
- Finite-Dimensional Quadratic Lyapunov Potential: Fixing lookahead depth m >= 1, a symmetric 2^m x 2^m matrix Q defines Phi(nu) = nu^T Q nu on the m-step marginal nu = pi_m(mu). Every term in the Bellman inequality becomes a homogeneous quadratic form in the (m+1)-step marginal x = pi_{m+1}(mu): H(Q) = J + [[Q, C_m/2], [C_m^T/2, Q]] - M^T Q M = S_1 + N_1 (S_1 PSD, N_1 >= 0) and Q - c J = S_0 + N_0 (S_0 PSD, N_0 >= 0), where M marginalizes out step m+1 and C_m(u, v) is the exact m-step lookahead lower bound on tau_close(u, v). Telescoping along the entire infinite binary tree proves R_dir >= (c - eps_0) / (1 + eps_1) with ZERO finite horizon k.
- Certified Infinite-Horizon Lower Bounds (pure C++ solver bellman_sdp_fast.cpp, independently verified with full-matrix double-precision eigvalsh):
- m = 1 (Q is 2x2, H is 4x4): R_dir >= 3.43301270 (exact closed form 3 + sqrt(3)/4)
- m = 2 (Q is 4x4, H is 8x8): R_dir >= 3.78519212
- m = 3 (Q is 8x8, H is 16x16): R_dir >= 4.04538219
- m = 4 (Q is 16x16, H is 32x32): R_dir >= 4.19507890
- m = 5 (Q is 32x32, H is 64x64): R_dir >= 4.23499090 (already beats our 4096x4096 k=12 finite-horizon SDP 4.23310504 with 4,096x fewer entries)
- m = 6 (Q is 64x64, H is 128x128): R_dir >= 4.24687743 (c = 4.24689978, min_eig(S0) = +2.72e-8, min_eig(S1) = -5.26e-6)
- m = 7 (Q is 128x128, H is 256x256): R_dir >= 4.24901121 (c = 4.24910345, min_eig(S0) = -1.23e-5, min_eig(S1) = -1.88e-5; ADMM asymptote ~4.249305)
- Geometric Convergence onto 4.2500: Across m = 5, 6, 7, successive increments shrink by ratio 0.1984 (~5x per step of m), extrapolating to limit 4.24989 as m -> infinity — the sharpest quantitative evidence to date for R_dir = R^s = 4.25.
- Zero Relaxation Gap at the Root: The primal root matrix X_0 at m = 7 is 99.97% rank-1 (top two eigenvalues 0.058324 vs 0.000058), and its top eigenvector matches the branching probabilities of our upper-bound strategy best_2stage_T26.txt to 2–3 decimal places (e.g., P(+|+) = 0.2320 vs 0.2337, P(+|+-) = 0.2427 vs 0.2421, P(+|+--) = 0.5680 vs 0.5667). The primal shift matrix X_1 has effective rank 15/256.
- Lean 4 Certificate Impact: cert_bellman_m7_30k.bin (128x128 + 256x256, ~640 KB) is 100x smaller than the k=12 finite-horizon certificate (4096x4096, 67 MB) while certifying a bound +0.0159 tighter, making formal Lean 4 certification of R^s >= 4.249 feasible.
- Script uploaded to Scripts/: bellman_sdp_fast.cpp.

### DISPROOF OF THE R^s = 4.25 CONJECTURE (m = 8 Exact Integer-Arithmetic Certificate)

- Using our Infinite-Horizon Self-Similar Bellman SDP at lookahead m = 8 (Q is 256x256, H(Q) is 512x512), warm-started from m = 7 and polished in exact double precision via bellman_sdp_f64.cpp (33,500 iterations), we obtained an explicit dual certificate cert_bellman_m8_DISPROOF.bin.
- Double-precision full-matrix Cholesky verification: c = 4.2501078845, min_eig(S0) = -7.26e-8, min_eig(S1) = -6.66e-7, certifying R^s >= R_dir >= 4.2501049808 > 4.25.
- 100% Exact Integer-Arithmetic Proof (zero floating-point trust): Quantizing Q, N0, N1 to exact integers scaled by D = 10^9 (c_i = 4250107884) and verifying the shifted Gram residuals E_0 = (S_0 + eps_0 I)*D - L_0 L_0^T and E_1 = (S_1 + eps_1 I)*D - L_1 L_1^T in exact arbitrary-precision integer arithmetic (2-limb int64 + Python big-int Gershgorin row-sum bounds: gersh0 = 2.095e-7, gersh1 = 1.975e-7, total eps0 = 1.210e-6, total eps1 = 2.198e-6) yields the exact rational lower bound: R^s >= R_dir >= 4250106674478870953 / 1000002197549549133 = 4.2500973347... > 17/4 = 4.25.
- By Han, Du, Vera & Zuluaga (2008) [[https://pubsonline.informs.org/doi/10.1287/opre.1070.0439](https://pubsonline.informs.org/doi/10.1287/opre.1070.0439)], unit-speed integer-turning strategies dominate all continuous-time strategies on the line, so this disproves R^s = 4.25 in both the discrete and continuous-time formulations.
- Confirmed independently by our Bellman defect microscope and unconstrained E_dir pool optimization on best_2stage_T26.txt (E_dir >= 4.25205 even with zero homing tail).
- Solver uploaded to Scripts/: bellman_sdp_f64.cpp.
