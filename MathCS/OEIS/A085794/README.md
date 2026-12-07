# OEIS A085794 — Lexicographically Least Infinite Square-Free Ternary Word (`MathCS.OEIS.A085794`)

Formalization of **OEIS A085794** in Lean 4 (`v4.36.0`, pure Lean 4 core — zero `sorry`, zero `native_decide`, zero custom axioms; only Lean's 3 standard axioms `[propext, Classical.choice, Quot.sound]`):

What is the lexicographically smallest infinite ternary word $w : \mathbb{N} \to \{0, 1, 2\}$ (equivalently $\{1, 2, 3\}$ on OEIS via $+1$) that contains no contiguous square $x \cdot x$?

This formalization establishes:
1. **Existence, uniqueness, and total computability** of OEIS A085794 (`a085794Computable` and `a085794Computable_is_A085794`), by formalizing the extendability bound of Shelton and Soni.
2. **Kernel-certified concrete values (`Statement.lean`)** for the exact first **500 terms** of OEIS A085794 (`a085794First500`), extending well beyond the 104 verified values listed on OEIS.

## Formalized Papers

The core extendability bound (`shelton_soni_extendability_bound`) and its finite-tree verification formalize the two papers:

1. **Robert O. Shelton**, *"Aperiodic words on three symbols. II"*, *Journal für die reine und angewandte Mathematik* 327 (1981), pp. 1–11 (`PaperII.lean`).
2. **Robert O. Shelton and Raj P. Soni**, *"Aperiodic words on three symbols. III"*, *Journal für die reine und angewandte Mathematik* 330 (1982), pp. 44–52 (`PaperIII.lean`, `PaperIIIArithmetic.lean`, `CertKernel.lean`–`CertBridge.lean`).

These build on the foundational fixing-block separation framework from Robert O. Shelton, *"Aperiodic words on three symbols"*, *Journal für die reine und angewandte Mathematik* 321 (1981), pp. 195–209 (`Finite.lean`), and Thue's overlap-freeness / Hall–Thue square-free word construction (`Base.lean`).

## Summary of Main Results

| **Result** | **Lean Declaration** | **Status** |
| --- | --- | --- |
| Formal specification of OEIS A085794 | `A085794.SquareFree`, `A085794.LexLe`, `A085794.IsA085794` | Formalized (`Base.lean`) |
| Thue–Morse overlap-freeness & Hall–Thue square-freeness | `A085794.tm_overlapFree`, `A085794.hallThue_squareFree` | Proved unconditionally (zero `sorry`) |
| Boundary-blocking infinite extendability criterion | `A085794.boundary_blocking_sound` | Proved unconditionally (`Base.lean`, `Finite.lean`) |
| Shelton's fixing-block separation & Block Length Inequality | `A085794.block_length_inequality` | Proved unconditionally (`Finite.lean`) |
| Paper II Doubling Lemma & Theorem 2 (`O(n^(2/3))` bound) | `A085794.paperII_theorems234_extendability`, `A085794.sheltonSoniBound` | Proved unconditionally (`PaperII.lean`) |
| Paper III finite certificate over all 347,656 words of $S(2..40)$ | `A085794Cert.tree_root_ok`, `A085794.paperIII_universal_cert40` | Pure C++ kernel checked (0 axioms in cert; `Certificate.lean`, `CertBridge.lean`) |
| Paper III Theorem 1 (Condition (4) with $m_0 = 13, I_0 = 66$) | `A085794.paperIII_theorem1_condition4` | Proved unconditionally (`PaperIII.lean`) |
| Explicit Shelton–Soni extendability bound | `A085794.shelton_soni_extendability_bound` | Proved unconditionally (`PaperIII.lean`) |
| Total computable sequence & correctness | `A085794.a085794Computable`, `A085794.a085794Computable_is_A085794` | Proved unconditionally (`PaperIII.lean`) |
| First 500 concrete values of OEIS A085794 | `A085794.a085794First500`, `A085794.a085794Computable_eq_first500`, `A085794.isA085794_eq_first500` | Proved unconditionally (`Statement.lean`) |

### Axiom Check

`Statement.lean` ends with explicit `#print axioms` checks confirming that the main theorems depend **only** on Lean's 3 standard axioms (no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms):

```text
'A085794.a085794Computable_eq_first500' depends on axioms: [propext, Classical.choice, Quot.sound]
'A085794.isA085794_eq_first500' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Concrete Values Overview (`Statement.lean`)

In `{0, 1, 2}` notation (add `1` to each entry for OEIS `{1, 2, 3}`), the sequence begins:

```text
0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, ...
```

`Statement.lean` certifies all **500 terms** (`a085794First500`) inside the Lean 4 C++ kernel in ~16 seconds by proving:
1. **Infinite extendability (`a085794First500_infinitelyExtendable`)**: glues `a085794First500` to the permuted shifted Hall–Thue word `Z500 i = 2 - hallThue (1 + i)` (which avoids `2 1 2`) via `boundary_blocking_sound`, certifying square-freeness of the 1,002-letter prefix with a depth-5 `WordTree` and an $O(L \log L)$ breaker-position certificate.
2. **Lexicographical minimality (`a085794First500_minimal`)**: certifies a short finite dead-end refutation tree (`DeadCert`, max depth 6) for every position $k < 500$ and every smaller letter $c < \text{a085794First500}[k]$.

## Known Issues & Future Work

- **Computable function `a085794Computable` is extremely slow (practically non-executable) and should be replaced by a very fast, formally proved computable algorithm:**
  - Although `a085794Computable` is total and formally proved to satisfy `IsA085794`, it decides `InfinitelyExtendable u` by running `decExtendableBy u (sheltonSoniBound u.length)` where
    $$\text{sheltonSoniBound}(n) = 83(\lfloor n^{1/3}\rfloor + 1)^2 + 562432 \ge 562515.$$
  - Furthermore, `decExtendableBy` in `Finite.lean` expands an unpruned ternary tree of depth $d$ ($3^d$ leaves) and only runs the $O(L^3)$ `checkFinSquareFree` check at depth `0`, rather than pruning immediately when a suffix square appears.
  - Because of this, directly reducing `a085794Computable` via `rfl`, `decide`, or `#eval` is completely infeasible even for index `0`, which is why `Statement.lean` had to certify the first 500 values indirectly via boundary blocking and finite dead-end certificates.
  - **Needed improvement:** Replace (or supplement) `a085794Computable` with a genuinely fast, formally verified computable algorithm—combining (a) incremental suffix-square pruning during DFS, (b) fast boundary-blocking / Hall–Thue gluing certificates (or a much tighter proven extendability test) to confirm infinite extendability in milliseconds instead of searching to depth $\ge 562{,}515$, and (c) compact bit-packed / array-backed state so that both runtime evaluation and kernel-checked proofs scale cleanly to thousands of terms.

## Directory Structure

```text
MathCS/OEIS/
├── A085794.lean                    # Top-level module importing PaperIII and Statement
└── A085794/
    ├── Base.lean                   # IsA085794, Thue–Morse, Hall–Thue, boundary-blocking lemma
    ├── Finite.lean                 # FinSquareFree, ExtendableBy, fixing blocks, Block Length Inequality
    ├── PaperII.lean                # Shelton Paper II: Lemmas 2–4, Theorem 2, sheltonSoniBound
    ├── PaperIIIArithmetic.lean     # Arithmetic & block-counting helpers for Paper III
    ├── CertKernel.lean             # Base-4 bit-packed Nat kernel primitives & NotExtCert verifier
    ├── CertGenerator.lean          # Untrusted certificate generator + direct C++ kernel Eq.refl builder
    ├── CertRoots.lean              # Depth-21 top subtree & chunk root split for S(2..40)
    ├── Subtrees00.lean .. Subtrees15.lean  # 16 balanced kernel-checked certificate shards
    ├── Certificate.lean            # Combines the 16 shards into A085794Cert.tree_root_ok
    ├── CertBridge.lean             # Bridges bit-packed certificate to List (Fin 3) semantics
    ├── PaperIII.lean               # Shelton & Soni Paper III Theorem 1, a085794Computable
    ├── Statement.lean              # Certified first 500 values + #print axioms checks
    └── README.md                   # Project overview, issues, and build instructions
```

## Building Locally

From the project root (with Lean `v4.36.0` configured via `lean-toolchain`):

```bash
lake build MathCS.OEIS.A085794
```

To build and check only the 500-value concrete statement and its `#print axioms` output (after dependencies are built):

```bash
lake build MathCS.OEIS.A085794.Statement
```

## References

- R. O. Shelton, *"Aperiodic words on three symbols"*, *Journal für die reine und angewandte Mathematik* 321 (1981), pp. 195–209.
- R. O. Shelton, *"Aperiodic words on three symbols. II"*, *Journal für die reine und angewandte Mathematik* 327 (1981), pp. 1–11.
- R. O. Shelton and R. P. Soni, *"Aperiodic words on three symbols. III"*, *Journal für die reine und angewandte Mathematik* 330 (1982), pp. 44–52.
- A. Thue, *"Über die gegenseitige Lage gleicher Teile gewisser Zeichenreihen"*, *Norske Vid. Selsk. Skr. I. Mat. Nat. Kl.* 1 (1912), pp. 1–67.
- OEIS Foundation Inc., *Entry A085794* in The On-Line Encyclopedia of Integer Sequences, <https://oeis.org/A085794>.
