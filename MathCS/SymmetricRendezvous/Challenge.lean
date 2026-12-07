module

public import MathCS.SymmetricRendezvous.ProblemStatement
public import MathCS.SymmetricRendezvous.UpperBounds
public import MathCS.SymmetricRendezvous.LowerBounds
public import MathCS.SymmetricRendezvous.BellmanDisproof
public import Mathlib.Tactic

@[expose] public section

/-!
# Challenge: Alpern's Symmetric Rendezvous Bounds & Unconditional Disproof of `R^s = 4.25`

Single consolidated entry point over the continuous-time Borel probability specification
matching Palomar Registry entry `PALOMAR-2026-12-05-000052`:

- Han, Du, Vera & Zuluaga (2008): `4.1520 ≤ R^s ≤ 4.2574` (width `0.10540`), conjecturing `R^s = 4.25`
- Palomar Registry (Dec 5, 2026): `4.199 ≤ R_U ≤ R^s ≤ 4.25452` (width `0.05552`)
- **This formalization (fully unconditional inside the Lean 4 kernel)**:
  ```
  17 / 4 < 85002364751836433 / 20000059290125880
         ≤ R_dir ≤ R_sym
         ≤ 17008469277751418912276166 / 3999401532588357324254660
  ```
  Numerically: `4.250105638127 ≤ R_dir ≤ R_sym ≤ 4.252753603048` (width `0.002648`,
  more than `20×` tighter than `PALOMAR-2026-12-05-000052` and `39×` tighter than HDVZ 2008).

  In clean decimal form:
  - Tight: `4.250105 ≤ R_dir ≤ R_sym ≤ 4.252754` (and `4.25010489 ≤ R_dir`)
  - Headline: `17/4 < 4.250097 ≤ R_dir ≤ R_sym ≤ 4.25276`
  - Disproof: `17/4 < R_sym` and `R_sym ≠ 17/4`

## Verification Hygiene
- Standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Zero `sorry`, zero custom axioms, zero `native_decide`, zero `unsafe`.
- Lower bound verified via 20 pure-`Nat` centrosymmetric Kronecker `decide +kernel` shards
  (`LowerShards/S0Shard{0..3}`, `LowerShards/S1Shard{0..15}`), HDVZ grid domination
  (`GridDomination.lean`), and infinite-tree Bellman telescoping (`BellmanBridge.lean`).
- Upper bound verified via 8 pure-`Nat` binary prefix-trie DFS `decide +kernel` shards
  (`UpperShards/UShard*`) and `Measure.infinitePi` renewal (`MarkovianUpper.lean`).
- Legacy `alpern_symmetric_rendezvous_bounds_k12` remains conditional on `LowerCertDirK12`;
  `bellmanCertM8 : BellmanCertM8` and `upperCertL27 : UpperCertL27` are both unconditionally
  inhabited.
-/

set_option autoImplicit false

namespace MathCS.SymmetricRendezvous

/-- **Exact Unconditional Master Theorem (`alpern_symmetric_rendezvous_bounds_exact`)**:
```
17 / 4 < 85002364751836433 / 20000059290125880
       ≤ R_dir ≤ R_sym
       ≤ 17008469277751418912276166 / 3999401532588357324254660
```
(`4.250105638126907 ≤ R_dir ≤ R_sym ≤ 4.252753603048148`). -/
theorem alpern_symmetric_rendezvous_bounds_exact :
    ENNReal.ofReal (17 / 4 : ℝ) < directedRendezvousValue ∧
    ENNReal.ofReal ((P_NUM_M8 : ℝ) / (Q_DEN_M8 : ℝ)) ≤ directedRendezvousValue ∧
    directedRendezvousValue ≤ symmetricRendezvousValue ∧
    symmetricRendezvousValue ≤ ENNReal.ofReal ((SUM_MU4_UPPER : ℝ) / (DEN_UPPER : ℝ)) :=
  ⟨directedRendezvousValue_gt_425,
   directedRendezvousValue_ge_m8_exact,
   R_dir_le_R_sym,
   symmetricRendezvousValue_le_L27_exact⟩

/-- **Tight Decimal Unconditional Master Theorem**:
`17/4 < 4.250105 ≤ R_dir ≤ R_sym ≤ 4.252754` (and `4.25010489 ≤ R_dir`). -/
theorem alpern_symmetric_rendezvous_bounds_tight :
    ENNReal.ofReal (17 / 4 : ℝ) < directedRendezvousValue ∧
    ENNReal.ofReal (4250105 / 1000000 : ℝ) ≤ directedRendezvousValue ∧
    directedRendezvousValue ≤ symmetricRendezvousValue ∧
    symmetricRendezvousValue ≤ ENNReal.ofReal (4252754 / 1000000 : ℝ) :=
  ⟨directedRendezvousValue_gt_425,
   lower_bound_dir_4250105,
   R_dir_le_R_sym,
   upper_bound_4252754⟩

/-- **Unconditional `4.25010489` Lower Bound**: matches and beats the `f64` header lower bound
`4.250104886167` of `Certificates/cert_m8_f64_40k.bin`. -/
theorem alpern_lower_bound_425010489 :
    ENNReal.ofReal (425010489 / 100000000 : ℝ) ≤ directedRendezvousValue ∧
    ENNReal.ofReal (425010489 / 100000000 : ℝ) ≤ symmetricRendezvousValue :=
  ⟨lower_bound_dir_425010489, le_trans lower_bound_dir_425010489 R_dir_le_R_sym⟩

/-- **Headline Unconditional Master Theorem (`alpern_symmetric_rendezvous_bounds`)**:
`17/4 < 4250097/1000000 ≤ R_dir ≤ R_sym ≤ 425276/100000`. -/
theorem alpern_symmetric_rendezvous_bounds :
    ENNReal.ofReal (17 / 4 : ℝ) < directedRendezvousValue ∧
    ENNReal.ofReal (4250097 / 1000000 : ℝ) ≤ directedRendezvousValue ∧
    directedRendezvousValue ≤ symmetricRendezvousValue ∧
    symmetricRendezvousValue ≤ ENNReal.ofReal (425276 / 100000 : ℝ) :=
  ⟨disproof_R_dir_gt_425 bellmanCertM8,
   lower_bound_dir_4250097 bellmanCertM8,
   R_dir_le_R_sym,
   upper_bound_425276 upperCertL27⟩

/-- **Unconditional Disproof of the 2008 Han–Du–Vera–Zuluaga Conjecture `R^s = 4.25`**:
`17 / 4 < R_sym` and `R_sym ≠ 17 / 4`. -/
theorem alpern_conjecture_425_is_false :
    ENNReal.ofReal (17 / 4 : ℝ) < symmetricRendezvousValue ∧
    symmetricRendezvousValue ≠ ENNReal.ofReal (17 / 4 : ℝ) :=
  ⟨disproof_R_sym_gt_425 bellmanCertM8,
   disproof_han_du_vera_zuluaga_conjecture bellmanCertM8⟩

/-- Earlier finite-horizon `k = 12` enclosure (conditional on `hD : LowerCertDirK12`,
with unconditional `upperCertL27`): `4.23310 ≤ R_dir ≤ R_sym ≤ 4.25276`. -/
theorem alpern_symmetric_rendezvous_bounds_k12 (hD : LowerCertDirK12) :
    ENNReal.ofReal (423310 / 100000 : ℝ) ≤ directedRendezvousValue ∧
    directedRendezvousValue ≤ symmetricRendezvousValue ∧
    symmetricRendezvousValue ≤ ENNReal.ofReal (425276 / 100000 : ℝ) :=
  ⟨lower_bound_dir_423310 hD, R_dir_le_R_sym, upper_bound_425276 upperCertL27⟩

/-- Strict numerical improvement over Han–Du–Vera–Zuluaga (2008) `[4.1520, 4.2574]`. -/
theorem beats_han_du_vera_zuluaga :
    (41520 / 10000 : ℝ) < 4250105 / 1000000 ∧
    (4252754 / 1000000 : ℝ) < 42574 / 10000 := by
  constructor <;> norm_num

/-- Strict numerical improvement over Palomar Registry `PALOMAR-2026-12-05-000052`
`4.199 ≤ R_U ≤ R^s ≤ 4.25452`. -/
theorem beats_palomar_2026 :
    (4199 / 1000 : ℝ) < 4250105 / 1000000 ∧
    (4252754 / 1000000 : ℝ) < 425452 / 100000 := by
  constructor <;> norm_num

end MathCS.SymmetricRendezvous
