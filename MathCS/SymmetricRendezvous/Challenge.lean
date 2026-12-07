module

public import MathCS.SymmetricRendezvous.ProblemStatement
public import MathCS.SymmetricRendezvous.UpperBounds
public import MathCS.SymmetricRendezvous.LowerBounds
public import MathCS.SymmetricRendezvous.BellmanDisproof
public import Mathlib.Tactic

@[expose] public section

/-!
# Challenge: Alpern's Symmetric Rendezvous Bounds & Disproof of `R^s = 4.25`

Single consolidated entry point (replacing the earlier duplicate `Challenge.lean` /
`Challenge_disproof.lean` files) over the Palomar-matching continuous-time Borel
probability specification (`PALOMAR-2026-12-05-000052`):

- Han, Du, Vera & Zuluaga (2008): `4.1520 ≤ R^s ≤ 4.2574` (width `0.10540`), conjecturing `R^s = 4.25`
- Palomar Registry (Dec 5, 2026): `4.199 ≤ R_U ≤ R^s ≤ 4.25452` (width `0.05552`, unconditional in Lean)
- Earlier `k = 12` finite-horizon SDP + `L = 27`: `4.23310 ≤ R_dir ≤ R_sym ≤ 4.25276`
- Infinite-horizon `m = 8` Bellman SDP + `L = 27` (exact integer-arithmetic verified externally):
  ```
  17 / 4 < 4250097 / 1000000 ≤ R_dir ≤ R_sym ≤ 425276 / 100000
  ```
  (Independently reproduced `m = 8` lower bound `4.2501036130 > 4.250097 > 4.25`,
  exact `__int128` `L = 27` upper bound `4.252753603048 < 4.25276`, width `0.002650`.)

## Verification Hygiene & Conditional Status
- Standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Zero `sorry`, zero custom axioms, zero `native_decide`.
- The problem statement (`PureStrategy`, `MixedStrategy`, `R_dir`, `R_sym`), ordering
  `R_dir ≤ R_sym`, algebraic SDP/Gershgorin/Bellman/renewal theorems, and exact rational
  comparisons are proved **unconditionally** in Lean.
- `alpern_symmetric_rendezvous_bounds`, `alpern_conjecture_425_is_false`, and
  `alpern_symmetric_rendezvous_bounds_k12` remain **conditional** on the explicit
  external-certificate hypotheses `BellmanCertM8`, `UpperCertL27`, and `LowerCertDirK12`
  until the matrix/block certificates and discrete-to-continuous bridges are replayed
  inside the Lean 4 kernel.
-/

set_option autoImplicit false

namespace MathCS.SymmetricRendezvous

/-- **Master Theorem (`alpern_symmetric_rendezvous_bounds`)** (conditional on external
exact-integer certificates `hB : BellmanCertM8` and `hU : UpperCertL27`):
`17/4 < 4250097/1000000 ≤ R_dir ≤ R_sym ≤ 425276/100000`. -/
theorem alpern_symmetric_rendezvous_bounds
    (hB : BellmanCertM8) (hU : UpperCertL27) :
    ENNReal.ofReal (17 / 4 : ℝ) < directedRendezvousValue ∧
    ENNReal.ofReal (4250097 / 1000000 : ℝ) ≤ directedRendezvousValue ∧
    directedRendezvousValue ≤ symmetricRendezvousValue ∧
    symmetricRendezvousValue ≤ ENNReal.ofReal (425276 / 100000 : ℝ) :=
  ⟨disproof_R_dir_gt_425 hB, lower_bound_dir_4250097 hB, R_dir_le_R_sym, upper_bound_425276 hU⟩

/-- Conditional disproof of the 2008 Han–Du–Vera–Zuluaga conjecture `R^s = 4.25`. -/
theorem alpern_conjecture_425_is_false (hB : BellmanCertM8) :
    ENNReal.ofReal (17 / 4 : ℝ) < symmetricRendezvousValue ∧
    symmetricRendezvousValue ≠ ENNReal.ofReal (17 / 4 : ℝ) :=
  ⟨disproof_R_sym_gt_425 hB, disproof_han_du_vera_zuluaga_conjecture hB⟩

/-- Earlier finite-horizon `k = 12` enclosure (conditional on `hD : LowerCertDirK12`
and `hU : UpperCertL27`): `4.23310 ≤ R_dir ≤ R_sym ≤ 4.25276`. -/
theorem alpern_symmetric_rendezvous_bounds_k12
    (hD : LowerCertDirK12) (hU : UpperCertL27) :
    ENNReal.ofReal (423310 / 100000 : ℝ) ≤ directedRendezvousValue ∧
    directedRendezvousValue ≤ symmetricRendezvousValue ∧
    symmetricRendezvousValue ≤ ENNReal.ofReal (425276 / 100000 : ℝ) :=
  ⟨lower_bound_dir_423310 hD, R_dir_le_R_sym, upper_bound_425276 hU⟩

/-- Strict numerical improvement over Han–Du–Vera–Zuluaga (2008) `[4.1520, 4.2574]`. -/
theorem beats_han_du_vera_zuluaga :
    (41520 / 10000 : ℝ) < 4250097 / 1000000 ∧
    (425276 / 100000 : ℝ) < 42574 / 10000 := by
  constructor <;> norm_num

/-- Strict numerical improvement over Palomar Registry `PALOMAR-2026-12-05-000052`
`4.199 ≤ R_U ≤ R^s ≤ 4.25452`. -/
theorem beats_palomar_2026 :
    (4199 / 1000 : ℝ) < 4250097 / 1000000 ∧
    (425276 / 100000 : ℝ) < 425452 / 100000 := by
  constructor <;> norm_num

end MathCS.SymmetricRendezvous
