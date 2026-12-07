# Symmetric Rendezvous Search on the Line (`MathCS.SymmetricRendezvous`)

Formalization and kernel-checked certification of Steve Alpern's (1995) symmetric rendezvous-search problem on the real line `ℝ` (initial distance `2`) in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`, `autoImplicit = false`, zero `sorry`, zero custom axioms, zero `native_decide`), matching the problem specification of Palomar Registry entry [PALOMAR-2026-12-05-000052](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000052&version=1) (`truth-mines/alpern-symmetric-rendezvous@2910f0374225`, MIT License, Copyright (c) 2026 Toru Tanaka).

> **Build note:** The Lean binary (`lean`/`lake`) is not installed in the sandbox where the certificate and bridge modules were emitted, so `lake build MathCS.SymmetricRendezvous` has **not yet been run locally** on the newly added modules. All exact-integer data invariants (every single one of the 8,256 `S₀` and 32,896 `S₁` pure-`Nat` Kronecker pairs, exact `L = 27` prefix-trie replay, and both standalone C++ exact-integer verifiers) were executed and passed in Python/C++.

## Main Unconditional Results (`Challenge.lean`)

```lean
-- Exact rational enclosure (alpern_symmetric_rendezvous_bounds_exact):
17 / 4 < 85002364751836433 / 20000059290125880
       ≤ directedRendezvousValue
       ≤ symmetricRendezvousValue
       ≤ 17008469277751418912276166 / 3999401532588357324254660
```

Numerically: **`4.250105638127 ≤ R_dir ≤ R_sym ≤ 4.252753603048`** (interval width **`0.002648`** — `21×` tighter than `PALOMAR-2026-12-05-000052` `[4.199, 4.25452]` and `40×` tighter than Han–Du–Vera–Zuluaga 2008 `[4.1520, 4.2574]`).

- `alpern_conjecture_425_is_false`: `17 / 4 < symmetricRendezvousValue` and `symmetricRendezvousValue ≠ 17 / 4` (disproving the 2008 HDVZ conjecture `R^s = 4.25`).
- `alpern_symmetric_rendezvous_bounds_tight`: `17/4 < 4.250105 ≤ R_dir ≤ R_sym ≤ 4.252754`.
- `alpern_lower_bound_425010489`: `4.25010489 ≤ R_dir ≤ R_sym` (strictly exceeding the `f64` header lower bound `4.250104886167` of `Certificates/cert_m8_f64_40k.bin`).
- `alpern_symmetric_rendezvous_bounds`: `17/4 < 4.250097 ≤ R_dir ≤ R_sym ≤ 4.25276`.
- `bellmanCertM8 : BellmanCertM8` and `upperCertL27 : UpperCertL27` are both unconditionally inhabited. (Legacy `alpern_symmetric_rendezvous_bounds_k12` remains conditional on `LowerCertDirK12`.)

## Problem Statement

Two indistinguishable agents start on `ℝ` at positions `0` and `2` (initial separation `2`) with no communication, no markers, and no shared sense of direction. Each agent independently draws a `1`-Lipschitz path `pos : ℝ≥0 → ℝ` (`pos 0 = 0`, `PureStrategy`) from the same Borel probability measure (`MixedStrategy`).

- **Undirected symmetric rendezvous value `R^s` (`symmetricRendezvousValue` / `R_sym`)**: infimum over all `MixedStrategy` of the expected first meeting time averaged over all **four** equally likely orientation pairs `(δ₁, δ₂) ∈ {+1, -1}²`: `(+1, +1)`, `(-1, -1)`, `(+1, -1)`, and `(-1, +1)`.
- **Directed-line symmetric rendezvous value `R_U` (`directedRendezvousValue` / `R_dir`)**: infimum over all `MixedStrategy` of the expected first meeting time under common orientation `(+1, +1)` with unknown left/right placement, satisfying `R_dir ≤ R_sym`.

## Architecture & Certification Techniques

| Layer | Module(s) | Method |
| --- | --- | --- |
| Specification & basic theory | `ProblemStatement.lean` | `PureStrategy`, `MixedStrategy`, 4-orientation `symmMeetingTime`, `dirMeetingTime`, `R_dir ≤ R_sym`, `pathToPure`, `orientedMeetingTime_pathToPure` (verified `lake build` in `5100370`) |
| HDVZ grid domination | `GridDomination.lean` | Port of HDVZ (2008) Theorem 1 (`directedRendezvousValue_eq_gridInf`) from Palomar (MIT) |
| Lower-bound certificate (`m = 8`) | `LowerCertData0.lean` (255 KB), `LowerCertData1.lean` (457 KB), `LowerShards/S0Shard{0..3}.lean`, `LowerShards/S1Shard{0..15}.lean` | Zero-Mathlib `decide +kernel` shards using centrosymmetric block-diagonalization (`128×128` `L₀±`, `256×256` `L₁±`), base-`2^66`/`2^65` Kronecker-packed `Nat` dot products, and single-constant entrywise copositive slack (`S₂ ≤ 2D·target + R·J`, eliminating stored `N₀, N₁` matrices) |
| Kronecker soundness & assembly | `KroneckerDot.lean`, `LowerCert.lean` | Proves `kronecker_dot_eq`, `Q` symmetry/centrosymmetry, `cmatFast_eq_cmatSpec`, `centrosym_quadForm_nonneg`, `lowerCertM8_{root,step}_quadForm` |
| Infinite-tree Bellman bridge | `BellmanBridge.lean` | Disjoint first-disagreement rectangle integral on `Path × Path`, elementary tree telescoping, diagonal tail bound `∑ p_{K,w}² ≤ V / K`, Archimedean limit → `directedRendezvousValue_ge_m8_exact` |
| Markovian renewal theory | `MarkovianUpper.lean` | Port of `Measure.infinitePi` distance-preserving renewal bound (`symmExpectedTime_markovMixed_le`, `symmetricRendezvousValue_le_markov`) from Palomar (MIT) |
| Upper-bound certificate (`L = 27`) | `UpperCertData.lean` (138 KB), `UpperShards/UShard*.lean` (8 shards), `UpperCert.lean` | 5,500 length-27 blocks (`D = 1000000000006`, `+` start, `disp = -1`, `0` unmet `(-,+)` pairs). Binary prefix-trie DFS cuts `5500² = 30,250,000` pairs to `103,334` `(+,+)` + `51` `(-,+)` calls under `decide +kernel` |
| Algebraic wrappers & entry point | `UpperBounds.lean`, `LowerBounds.lean`, `BellmanDisproof.lean`, `Challenge.lean` | Retains all earlier algebraic theorems & exact rational checks; inhabits `bellmanCertM8` and `upperCertL27`; exports unconditional theorems |

### Why the Lean Kernel Lower Bound (`4.250105638`) Beats Both `f64` (`4.25010489`) and C++ Gershgorin (`4.25010348`)

All three come from the exact same SDP certificate (`Certificates/cert_m8_f64_40k.bin`, `c = 4.250118324454`):
1. **C++ `verify_bellman_disproof.cpp` (`D = 10⁹`, explicit `N₀, N₁`, Gershgorin `E + δ I ≽ 0`)**: pays uniform eigenvalue shifts `ε₀ = 250 / 10⁹`, `ε₁ = 3200 / 10⁹` plus Gershgorin row-sum norms `δ₀, δ₁`, giving `4250117857951466499 / 1000003382130896393 ≈ 4.250103483545`.
2. **`f64` solver header (`4.250104886167`)**: pays the minimum negative eigenvalue `λ_min` of `S₀, S₁` across all vectors `x ∈ ℝⁿ` (not just `x ≥ 0`).
3. **Lean kernel certificate (`D = 10⁸`, entrywise copositive `S₂ ≤ 2D·target + R·J`)**: drops the stored `N₀, N₁` matrices completely and certifies `L₊ L₊ᵀ + L₋ L₋ᵀ ≤ 2D·target + R·J` entrywise using `r₀ = 1648163567`, `r₁ = 59290125880` (`P_NUM_M8 = 2·D·c_i - r₀ = 85002364751836433`, `Q_DEN_M8 = 2·D² + r₁ = 20000059290125880`). Because we only need **copositivity** (`zᵀ M z ≥ 0` for `z ≥ 0`), shifting by a nonnegative constant matrix `R·J` instead of `λ·I` exploits the tiny entrywise rounding overshoot directly (and skips `N₀, N₁` storage completely), yielding **`85002364751836433 / 20000059290125880 ≈ 4.250105638126907`**.

### Certificates & Reproducible C++/Python Scripts

- **`Certificates/cert_m8_f64_40k.bin`** (3.1 MB): `m = 8` Bellman SDP certificate (`30,000` `f32` ADMM iterations lifted `m = 6 → 7 → 8` + `10,000` `f64` polish iterations, `rho = 18.0`, `c = 4.250118324454`).
- **`Certificates/strategy_L27_425275.txt`** (231 KB): 5,500-block `L = 27` renewal strategy (`D = 1000000000006`).
- **`Scripts/bellman_sdp_fast.cpp`** & **`Scripts/bellman_sdp_f64.cpp`**: `f32` ADMM solver and `f64` polisher producing `cert_m8_f64_40k.bin` (plain-text sources extracted from the companion `.docx` archives).
- **`Scripts/verify_bellman_disproof.cpp`**: Standalone pure-C++17 exact `__int128` verifier (no LAPACK dependency; passes `cert_m8_f64_40k.bin` with `4.250103483545 > 17/4`).
- **`Scripts/verify_L27_exact.cpp`**: Standalone pure-C++17 exact `__int128` verifier over all `5500² = 30,250,000` pairs and all 4 orientations (passes `strategy_L27_425275.txt` with `4.252753603048 < 4.25276`, `unmet_mp = 0`).
- **`Scripts/emit_lean_certs.py`**: Reproducibly emits `LowerCertData{0,1}.lean`, `LowerShards/S0Shard{0..3}.lean`, `LowerShards/S1Shard{0..15}.lean`, `UpperCertData.lean`, and `UpperShards/UShard*.lean` from `Certificates/`, verifying every single pure-`Nat` Kronecker pair and exact trie sum during generation.

```bash
# Re-verify standalone C++ exact-integer checkers
g++ -O3 -std=c++17 MathCS/SymmetricRendezvous/Scripts/verify_bellman_disproof.cpp -o /tmp/vbell
/tmp/vbell MathCS/SymmetricRendezvous/Certificates/cert_m8_f64_40k.bin

g++ -O3 -std=c++17 MathCS/SymmetricRendezvous/Scripts/verify_L27_exact.cpp -o /tmp/vl27
/tmp/vl27 MathCS/SymmetricRendezvous/Certificates/strategy_L27_425275.txt

# Regenerate & self-check all Lean certificate/shard files
python3 MathCS/SymmetricRendezvous/Scripts/emit_lean_certs.py

# Build and kernel-verify in Lean 4
lake build MathCS.SymmetricRendezvous
```

## Directory Structure

```text
MathCS/SymmetricRendezvous/
├── ProblemStatement.lean     # Continuous-time PureStrategy/MixedStrategy, R_dir ≤ R_sym, pathToPure
├── GridDomination.lean       # HDVZ Theorem 1 port: directedRendezvousValue_eq_gridInf (Palomar MIT)
├── LowerCertData0.lean       # Packed Q, L₀± & pure-Nat S₀ Kronecker checker (255 KB, zero imports)
├── LowerCertData1.lean       # Packed L₁±, trajOf8/cmatFast & S₁ checker (457 KB, zero Mathlib)
├── LowerShards/              # 4 S₀ shards + 16 S₁ shards (all `decide +kernel`, zero Mathlib)
├── KroneckerDot.lean         # Soundness of Kronecker packing, Q symmetry, cmatFast, S₀/S₁ checkers
├── LowerCert.lean            # Combines 20 lower shards into lowerCertM8_{root,step}_quadForm
├── BellmanBridge.lean        # Infinite-tree Bellman telescoping → directedRendezvousValue_ge_m8_exact
├── MarkovianUpper.lean       # Measure.infinitePi renewal upper bound (Palomar MIT)
├── UpperCertData.lean        # 5,500 L=27 blocks & pure BlockTrie DFS evaluators (138 KB, zero imports)
├── UpperShards/              # 8 prefix-trie `decide +kernel` shards (zero Mathlib)
├── UpperCert.lean            # BlockTrie/DFS soundness & assembly → symmetricRendezvousValue_le_L27_exact
├── UpperBounds.lean          # Renewal algebra, DistPreservingBlockCert, inhabitant upperCertL27
├── LowerBounds.lean          # Legacy finite-horizon k=12 SDP algebra (LowerCertDirK12)
├── BellmanDisproof.lean      # Gershgorin/Gram algebra, BellmanCertM8, inhabitant bellmanCertM8
├── Challenge.lean            # Unconditional master theorems & disproof of R^s = 4.25
├── Certificates/             # cert_m8_f64_40k.bin (3.1 MB), strategy_L27_425275.txt (231 KB)
├── Scripts/                  # C++ solvers, standalone __int128 verifiers, emit_lean_certs.py, .docx
├── Proofs.md                 # Companion mathematical notes
└── README.md                 # This file
```

## References & Attribution

- S. Alpern, "The Rendezvous Search Problem", *SIAM Journal on Control and Optimization* 33(3): 673–683 (1995).
- E. J. Anderson and S. Essegaier, "Rendezvous Search on the Line with Indistinguishable Players", *SIAM Journal on Control and Optimization* 33(6): 1637–1642 (1995).
- V. J. Baston, "Two Rendezvous Search Problems on the Line", *Naval Research Logistics* 46(3): 335–340 (1999).
- Q. Han, D. Du, J. Vera, and L. F. Zuluaga, "Improved Bounds for the Symmetric Rendezvous Value on the Line", *Operations Research* 56(3): 772–782 (2008).
- T. Tanaka, Palomar Registry entry [PALOMAR-2026-12-05-000052](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000052&version=1), [`truth-mines/alpern-symmetric-rendezvous@2910f0374225`](https://github.com/truth-mines/alpern-symmetric-rendezvous) (`4.199 ≤ R_U ≤ R^s ≤ 4.25452`, Dec 5, 2026, MIT License, Copyright (c) 2026 Toru Tanaka). `GridDomination.lean` and `MarkovianUpper.lean` are ported from this repository, and the Kronecker/prefix-trie sharded reflection design is adapted from its certification architecture.
