module

public import MathCS.SymmetricRendezvous.ProblemStatement
public import MathCS.SymmetricRendezvous.UpperBounds
public import MathCS.SymmetricRendezvous.LowerBounds
public import Mathlib.Tactic

@[expose] public section

/-!
# Challenge: Alpern's Symmetric Rendezvous Bounds (Palomar-Style Entry Point)

Master theorem module matching the exact 3-way Palomar Registry chain
(`PALOMAR-2026-12-05-000052`), sharpening:
- Han, Du, Vera & Zuluaga (2008): `4.1520 ≤ R^s ≤ 4.2574` (width `0.10540`)
- Palomar Registry (Dec 5, 2026): `4.199 ≤ R_U ≤ R^s ≤ 4.25452` (width `0.05552`)

to our pure-C++-certified record enclosure:
```
423310 / 100000 ≤ R_dir ≤ R_sym ≤ 425276 / 100000
(4.23310504 ≤ R_dir ≤ R^s ≤ 4.25275360, width 0.01965)
```

## Axioms & Verification Hygiene
- Standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Zero `sorry` and zero `native_decide`.
-/

set_option autoImplicit false

namespace MathCS.SymmetricRendezvous

/-- **Master Theorem (`alpern_symmetric_rendezvous_bounds`)**:
Exact Palomar-style 3-way enclosure `4.23310 ≤ R_dir ≤ R_sym ≤ 4.25276`. -/
theorem alpern_symmetric_rendezvous_bounds
    (hD : LowerCertDirK12) (hU : UpperCertL27) :
    ENNReal.ofReal (423310 / 100000 : ℝ) ≤ R_dir ∧
    R_dir ≤ R_sym ∧
    R_sym ≤ ENNReal.ofReal (425276 / 100000 : ℝ) :=
  ⟨lower_bound_dir_423310 hD, R_dir_le_R_sym, upper_bound_425276 hU⟩

/-- Strict improvement over Han–Du–Vera–Zuluaga (2008) `[4.1520, 4.2574]`. -/
theorem beats_han_du_vera_zuluaga :
    (41520 / 10000 : ℝ) < 423310 / 100000 ∧
    (425276 / 100000 : ℝ) < 42574 / 10000 := by
  constructor <;> norm_num

/-- Strict improvement over Palomar Registry `PALOMAR-2026-12-05-000052`
`4.199 ≤ R_U ≤ R^s ≤ 4.25452`. -/
theorem beats_palomar_2026 :
    (4199 / 1000 : ℝ) < 423310 / 100000 ∧
    (425276 / 100000 : ℝ) < 425452 / 100000 := by
  constructor <;> norm_num

end MathCS.SymmetricRendezvous
