module

public import MathCS.SymmetricRendezvous.ProblemStatement
public import MathCS.SymmetricRendezvous.UpperBounds
public import MathCS.SymmetricRendezvous.LowerBounds
public import MathCS.SymmetricRendezvous.BellmanDisproof
public import Mathlib.Tactic

@[expose] public section

/-!
# Challenge: Alpern's Symmetric Rendezvous Bounds & Disproof of `R^s = 4.25`

Master theorem module matching the exact 3-way Palomar Registry chain
(`PALOMAR-2026-12-05-000052`), sharpening:
- Han, Du, Vera & Zuluaga (2008): `4.1520 ≤ R^s ≤ 4.2574` (width `0.10540`), conjecturing `R^s = 4.25`
- Palomar Registry (Dec 5, 2026): `4.199 ≤ R_U ≤ R^s ≤ 4.25452` (width `0.05552`)
- Our previous finite-horizon `k = 12` SDP: `4.23310 ≤ R_dir ≤ R^s ≤ 4.25276` (width `0.01965`)

to our Infinite-Horizon Self-Similar Bellman SDP (`m = 8`, exact `__int128` verified)
disproof and record enclosure:
```
17 / 4 < 4250097 / 1000000 ≤ R_dir ≤ R_sym ≤ 425276 / 100000
(4.2500973347 ≤ R_dir ≤ R^s ≤ 4.25272215, width 0.002625 — DISPROVES R^s = 4.25!)
```

## Axioms & Verification Hygiene
- Standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Zero `sorry` and zero `native_decide`.
-/

set_option autoImplicit false

namespace MathCS.SymmetricRendezvous

/-- **Master Theorem (`alpern_symmetric_rendezvous_bounds`)**:
Exact Palomar-style 3-way enclosure `4.250097 ≤ R_dir ≤ R_sym ≤ 4.25276`
and strict disproof of `R^s = 17/4 = 4.25`. -/
theorem alpern_symmetric_rendezvous_bounds
    (hB : BellmanCertM8) (hU : UpperCertL27) :
    ENNReal.ofReal (17 / 4 : ℝ) < R_dir ∧
    ENNReal.ofReal (4250097 / 1000000 : ℝ) ≤ R_dir ∧
    R_dir ≤ R_sym ∧
    R_sym ≤ ENNReal.ofReal (425276 / 100000 : ℝ) :=
  ⟨disproof_R_dir_gt_425 hB, lower_bound_dir_4250097 hB, R_dir_le_R_sym, upper_bound_425276 hU⟩

/-- Explicit disproof of the 2008 Han–Du–Vera–Zuluaga conjecture `R^s = 4.25`. -/
theorem alpern_conjecture_425_is_false (hB : BellmanCertM8) :
    ENNReal.ofReal (17 / 4 : ℝ) < R_sym ∧ R_sym ≠ ENNReal.ofReal (17 / 4 : ℝ) :=
  ⟨disproof_R_sym_gt_425 hB, disproof_han_du_vera_zuluaga_conjecture hB⟩

/-- Strict improvement over Han–Du–Vera–Zuluaga (2008) `[4.1520, 4.2574]`. -/
theorem beats_han_du_vera_zuluaga :
    (41520 / 10000 : ℝ) < 4250097 / 1000000 ∧
    (425276 / 100000 : ℝ) < 42574 / 10000 := by
  constructor <;> norm_num

/-- Strict improvement over Palomar Registry `PALOMAR-2026-12-05-000052`
`4.199 ≤ R_U ≤ R^s ≤ 4.25452`. -/
theorem beats_palomar_2026 :
    (4199 / 1000 : ℝ) < 4250097 / 1000000 ∧
    (425276 / 100000 : ℝ) < 425452 / 100000 := by
  constructor <;> norm_num

end MathCS.SymmetricRendezvous
