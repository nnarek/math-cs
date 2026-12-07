# Symmetric Rendezvous Search on the Line (`MathCS.SymmetricRendezvous`)

Formalization of Steve Alpern's (1995) symmetric rendezvous-search problem on the real line `ℝ` (initial distance `2`) in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`, `autoImplicit = false`, zero `sorry`, zero custom axioms, zero `native_decide`), matching the problem specification of Palomar Registry entry [PALOMAR-2026-12-05-000052](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000052&version=1).

## Problem Statement

Two indistinguishable agents start on `ℝ` at positions `0` and `2` (initial separation `2`) with no communication, no markers, and no shared sense of direction. Each agent independently draws a `1`-Lipschitz path `pos : ℝ≥0 → ℝ` (`pos 0 = 0`, `PureStrategy`) from the same Borel probability measure (`MixedStrategy`).

- **Undirected symmetric rendezvous value `R^s` (`symmetricRendezvousValue` / `R_sym`)**: infimum over all `MixedStrategy` of the expected first meeting time averaged over all **four** equally likely orientation pairs `(δ₁, δ₂) ∈ {+1, -1}²`: `(+1, +1)`, `(-1, -1)`, `(+1, -1)`, and `(-1, +1)`.
- **Directed-line symmetric rendezvous value `R_U` (`directedRendezvousValue` / `R_dir`)**: infimum over all `MixedStrategy` of the expected first meeting time under common orientation `(+1, +1)` with unknown left/right placement, satisfying `R_dir ≤ R_sym`.

By the Han–Du–Vera–Zuluaga (2008) grid-domination theorem, unit-speed integer-turning walks (`Path := ℕ → Bool`) achieve the exact same infimum `R_U` (and embed isometrically into `PureStrategy` via piecewise-linear interpolation `pathToPure`, proved in `ProblemStatement.lean`).

## Verification Status

It is important to distinguish between **unconditional Lean-kernel proofs** and **externally verified exact integer-arithmetic bounds**:

| Layer | Result | Status |
| --- | --- | --- |
| Problem statement (`PureStrategy`, `MixedStrategy`, 4-orientation `symmMeetingTime`, `dirMeetingTime`, `R_dir`, `R_sym`) | `ProblemStatement.lean` | Matches `PALOMAR-2026-12-05-000052` (Lean 4) |
| Measurability of `orientedMeetingTime`, fair coin-flip symmetrization `dirExpectedTime_symmetrize`, ordering `R_dir ≤ R_sym` | `ProblemStatement.lean` | Proved unconditionally in Lean 4 |
| Continuous deterministic impossibility (`orientedMeetingTime 1 1 s s = ⊤`, `dirac_dirExpectedTime_top`) | `ProblemStatement.lean` | Proved unconditionally in Lean 4 |
| Discrete 4-orientation `Orient`, parity invariant `even_sep`, `pathToPure` 1-Lipschitz embedding & exact no-crossing theorem `orientedMeetingTime_pathToPure` | `ProblemStatement.lean` | Proved unconditionally in Lean 4 |
| Algebraic renewal inequalities (`renewal_ratio_le`, `int_renewal_bound`, `int_renewal_bound_four`, `DistPreservingBlockCert.le_R_sym`) | `UpperBounds.lean` | Proved unconditionally in Lean 4 |
| Finite-horizon SDP algebraic lemmas (`row_dominance_reduction`, `cholesky_weyl_sdp_lower_bound`, `block_circulant_quadForm_decomp`, `self_play_fixed_point_lower_bound`) | `LowerBounds.lean` | Proved unconditionally in Lean 4 |
| Infinite-horizon Bellman SDP algebraic lemmas (`gershgorin_quadForm_bound`, `exact_gram_root_lower_bound`, `exact_gram_bellman_step`, `bellman_telescoping_limit`, `BellmanMatrixCert`) | `BellmanDisproof.lean` | Proved unconditionally in Lean 4 |
| Kernel-verified exact rational inequalities (`record_L25_exact_bound`, `record_L27_exact_bound`, `exact_rational_disproof_gt_425`, `reproduced_m8_disproof_gt_4250100`, etc.) | `UpperBounds.lean`, `BellmanDisproof.lean` | Proved unconditionally in Lean 4 (`norm_num`) |
| **Upper bound `R^s ≤ 4.252753603048 < 4.25276`** (5,500-block `L = 27` strategy, `Scripts/strategy_L27_425275.docx`) | `upper_bound_425276` (`UpperCertL27`) | **Verified externally in exact `__int128` arithmetic**; conditional hypothesis in Lean 4 |
| **Lower bound `R^s ≥ R_dir ≥ 4.250103612966 > 4.250097 > 17/4 = 4.25`** (`m = 8` Bellman SDP, **disproves `R^s = 4.25`**) | `lower_bound_dir_4250097`, `disproof_R_sym_gt_425` (`BellmanCertM8`) | **Independently reproduced & verified externally in exact integer arithmetic** (both C++ `__int128` & Python 2-limb); conditional hypothesis in Lean 4 |
| Master enclosure `17/4 < 4250097/1000000 ≤ R_dir ≤ R_sym ≤ 425276/100000` | `Challenge.alpern_symmetric_rendezvous_bounds` | Conditional on `BellmanCertM8` and `UpperCertL27` |

### Summary of Independently Verified Exact Bounds

1. **Lower bound (disproof of `R^s = 17/4 = 4.25`) — `m = 8` Infinite-Horizon Self-Similar Bellman SDP**:
   - Every atomless probability measure `μ` on `{+1, -1}^ℕ` satisfies the exact tree-splitting recursion:
     `V(μ) = 1 + p² V(μ₊) + (1 - p)² V(μ₋) + p(1 - p) E[τ_close(μ₊, μ₋)]`,
     where `τ_close(u, v) = inf { r ≥ 1 : S_v(r) - S_u(r) = 4 }`. (Measures with an atom have `V(μ) = ∞`.)
   - A symmetric `2^m × 2^m` matrix `Q` defines the Lyapunov potential `Φ(ν) = νᵀ Q ν` on `m`-step marginals. Certified dual feasibility `Q - c J - N₀ + ε₀ I = L₀ L₀ᵀ + E₀` and `F₁ - (Mᵀ Q M - blkdiag(Q, Q)) - N₁ + ε₁ I = L₁ L₁ᵀ + E₁` (`N₀, N₁ ≥ 0`, exact integer Gram matrices `L₀, L₁`, Gershgorin row-sum bounds `δ₀, δ₁`) telescopes over the infinite binary tree to prove `R_dir ≥ (c - ε₀ - δ₀) / (1 + ε₁ + δ₁)`.
   - Re-solving from scratch (`Scripts/bellman_sdp_fast.cpp.docx` lifted `m = 6 → 7 → 8` for 30,000 `f32` ADMM iterations, polished 10,000 `f64` iterations with `Scripts/bellman_sdp_f64.cpp.docx`, `rho = 18.0`, `D = 10⁹`, `c_i = 4250118324`):
     - Independent Python 2-limb exact-integer verifier (`eps0_i = 207`, `eps1_i = 3173`, `g0 = 222880838294`, `g1 = 187189384472`):
       `R_dir ≥ 4250117894119161706 / 1000003360189384472 ≈ 4.250103612966 > 4.250100 > 4.250097 > 17/4`.
     - `Scripts/verify_bellman_disproof.cpp.docx` exact `__int128` verifier (`eps0_i = 250`, `eps1_i = 3200`, `g0 = 216366689291`, `g1 = 182036510777`):
       `R_dir ≥ 4250117857633310709 / 1000003382036510777 ≈ 4.2501034836 > 4.250100 > 4.250097 > 17/4`.
     - Original reported `m = 8` exact rational (`c_i = 4250107884`, binary `.bin` not committed):
       `4250106674478870953 / 1000002197549549133 ≈ 4.2500973347 > 4.250097 > 17/4`.
   - Certified progression across `m = 1..8`:
     - `m = 1`: `3.43301270` (`3 + √3 / 4`)
     - `m = 2`: `3.78519212`
     - `m = 3`: `4.04538645`
     - `m = 4`: `4.19496187`
     - `m = 5`: `4.23466190`
     - `m = 6`: `4.24682163`
     - `m = 7`: `4.24925008`
     - `m = 8`: `4.25010361` (exact integer-verified `> 17/4 = 4.25`)

2. **Upper bound — `L = 27` 5,500-block distance-preserving renewal strategy (`Scripts/strategy_L27_425275.docx`)**:
   - All `K = 5,500` blocks are distinct, length `27`, start with `+`, have net displacement `-1`, and strictly positive integer weights summing to `D = 1,000,000,000,006` (scaled by `10¹²`).
   - Exact `__int128` check over all `5500² = 30,250,000` ordered pairs and all 4 orientations (`0` unmet `(-,+)` pairs):
     - `sum_mu4 = 17,008,469,277,751,418,912,276,166`
     - `sum_q4  = 598,467,459,642,675,745,484`
     - `den = 4 D² - sum_q4 = 3,999,401,532,588,357,324,254,660`
     - **`E_sym = sum_mu4 / den ≈ 4.252753603048 < 425276 / 100000 = 4.25276`**.
   - Also verified: `Scripts/strategy_L25_42537.docx` (`K = 2,791`, `L = 25`, `D = 1,000,000,000,015`):
     `E_sym = 17009188893797840490839420 / 3998679881097536815673024 ≈ 4.253701071247 < 4.25371`.
   - Note: An earlier note mentioned a 2-stage unpinched strategy achieving `4.25272215`, along with binary files `cert_bellman_m8_DISPROOF.bin` and `cert_dir_k12.bin`. The data files `best_2stage_T26.txt`, `stage2_tail.txt`, and the `.bin` files are not checked into this repository; only the solver/verifier source files and `strategy_L25_42537.docx` / `strategy_L27_425275.docx` are stored under `Scripts/`.

### What Remains for a Fully Unconditional Lean-Kernel Proof

To discharge `BellmanCertM8` and `UpperCertL27` inside the Lean 4 kernel (as Palomar `PALOMAR-2026-12-05-000052` does for `[4.199, 4.25452]`):
1. Formalize continuous-to-discrete grid domination (`directedRendezvousValue = R_dir_discrete`) in Lean.
2. Formalize the measure-theoretic tree-splitting recursion and telescoping limit on Cantor space `ℕ → Bool` (`BellmanMatrixCert.bound ≤ R_dir_discrete`).
3. Embed and kernel-verify the quantized integer `m = 8` Gram certificate (`256×256` and `512×512`) and the `L = 27` renewal block distribution (via `Measure.infinitePi` pushforward through `pathToPure`).

## Directory Structure

```text
MathCS/SymmetricRendezvous/
├── ProblemStatement.lean  # Palomar-matching PureStrategy/MixedStrategy, 4 orientations, R_dir ≤ R_sym, pathToPure
├── UpperBounds.lean       # 4-orientation renewal inequality, DistPreservingBlockCert, exact L=25/L=27 ratios
├── LowerBounds.lean       # Row dominance, block-circulant decomp, Cholesky Frobenius SDP, self-play bound
├── BellmanDisproof.lean   # Gershgorin bound, exact Gram root/step lemmas, BellmanMatrixCert, m=8 exact ratios
├── Challenge.lean         # Single canonical entry point (consolidates former Challenge_disproof.lean)
├── Proofs.md              # Companion mathematical notes
├── Scripts/               # C++ solvers/verifiers and L=25 / L=27 strategy files (.cpp and .docx)
└── README.md              # This file
```

## Build

```bash
lake build MathCS.SymmetricRendezvous
```

## References

- S. Alpern, "The Rendezvous Search Problem", *SIAM Journal on Control and Optimization* 33(3): 673–683 (1995).
- E. J. Anderson and S. Essegaier, "Rendezvous Search on the Line with Indistinguishable Players", *SIAM Journal on Control and Optimization* 33(6): 1637–1642 (1995).
- V. J. Baston, "Two Rendezvous Search Problems on the Line", *Naval Research Logistics* 46(3): 335–340 (1999).
- Q. Han, D. Du, J. Vera, and L. F. Zuluaga, "Improved Bounds for the Symmetric Rendezvous Value on the Line", *Operations Research* 56(3): 772–782 (2008).
- Palomar Registry entry [PALOMAR-2026-12-05-000052](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000052&version=1) (`4.199 ≤ R_U ≤ R^s ≤ 4.25452`, Dec 5, 2026).
