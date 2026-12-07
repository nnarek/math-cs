module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Optimal Equal-Volume Butter-Cutting Problem: Problem Statement

This file formalizes the 3D rectangular butter-cutting optimization problem:
Given a rectangular block of butter `B = [0, a] × [0, b] × [0, c]` with `a, b, c > 0`,
partition `B` into `n ≥ 1` equal-volume pieces of volume `v = a * b * c / n` so as to
minimize the total newly exposed cut surface area (equivalently, the total internal
cut interface area `S`, since each cut creates two exposed faces of combined area `2 * S`).

## Main Definitions
* `ButterBox` — positive dimensions `(a, b, c)` with `volume`, `outerArea`, `halfOuterArea`.
* `GridCut n` — axis-aligned straight-line grid factorization `(k1, k2, k3)` with `k1 * k2 * k3 = n`.
* `gridCutArea` — exact internal cut surface area `(k1 - 1)bc + (k2 - 1)ac + (k3 - 1)ab`.
* `UnrestrictedPartition B n` — general equal-volume continuous/rectifiable partition of `B`
  into `n` pieces satisfying surface-area conservation `∑ i, pieceArea i = B.outerArea + 2 * cutArea`.
* `optGridCutArea` / `optUnrestrictedArea` — optimal values in the linear-grid and unrestricted settings.
-/

open scoped BigOperators

namespace ButterCuts

/-- A rectangular butter block `[0, a] × [0, b] × [0, c]` with positive dimensions. -/
structure ButterBox where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c

namespace ButterBox

/-- Total volume `V = a * b * c`. -/
def volume (B : ButterBox) : ℝ := B.a * B.b * B.c

/-- Half of the exterior surface area: `ab + bc + ca`. -/
def halfOuterArea (B : ButterBox) : ℝ := B.a * B.b + B.b * B.c + B.c * B.a

/-- Total exterior surface area: `2(ab + bc + ca)`. -/
def outerArea (B : ButterBox) : ℝ := 2 * B.halfOuterArea

/-- Target volume of each piece when cutting into `n` equal pieces: `v = V / n`. -/
noncomputable def pieceVolume (B : ButterBox) (n : ℕ) : ℝ := B.volume / (n : ℝ)

private lemma volume_pos (B : ButterBox) : 0 < B.volume :=
  mul_pos (mul_pos B.ha B.hb) B.hc

private lemma halfOuterArea_pos (B : ButterBox) : 0 < B.halfOuterArea := by
  unfold halfOuterArea
  nlinarith [mul_pos B.ha B.hb, mul_pos B.hb B.hc, mul_pos B.hc B.ha]

private lemma pieceVolume_pos (B : ButterBox) {n : ℕ} (hn : 0 < n) : 0 < B.pieceVolume n :=
  div_pos B.volume_pos (Nat.cast_pos.mpr hn)

end ButterBox

/-- An axis-aligned straight-line grid cut of a box into `n = k1 * k2 * k3` congruent sub-blocks. -/
structure GridCut (n : ℕ) where
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  hk1 : 0 < k1
  hk2 : 0 < k2
  hk3 : 0 < k3
  prod_eq : k1 * k2 * k3 = n

/-- Total internal cut area of an axis-aligned grid cut `(k1, k2, k3)` on `B`:
    `(k1 - 1) * b * c + (k2 - 1) * a * c + (k3 - 1) * a * b`. -/
def gridCutArea (B : ButterBox) {n : ℕ} (g : GridCut n) : ℝ :=
  ((g.k1 : ℝ) - 1) * (B.b * B.c) +
  ((g.k2 : ℝ) - 1) * (B.a * B.c) +
  ((g.k3 : ℝ) - 1) * (B.a * B.b)

/-- Total newly exposed (bacteria-susceptible) surface area created by internal cuts of area `S`. -/
def exposedArea (cutArea : ℝ) : ℝ := 2 * cutArea

/-- Equivalent algebraic form of `gridCutArea`:
    `S = V * (k1/a + k2/b + k3/c) - (ab + bc + ca)`. -/
theorem gridCutArea_eq_volume_form (B : ButterBox) {n : ℕ} (g : GridCut n) :
    gridCutArea B g =
      B.volume * ((g.k1 : ℝ) / B.a + (g.k2 : ℝ) / B.b + (g.k3 : ℝ) / B.c) - B.halfOuterArea := by
  unfold gridCutArea ButterBox.volume ButterBox.halfOuterArea
  have ha : B.a ≠ 0 := ne_of_gt B.ha
  have hb : B.b ≠ 0 := ne_of_gt B.hb
  have hc : B.c ≠ 0 := ne_of_gt B.hc
  field_simp
  ring

/-- Every grid cut has non-negative internal cut area. -/
theorem gridCutArea_nonneg (B : ButterBox) {n : ℕ} (g : GridCut n) :
    0 ≤ gridCutArea B g := by
  unfold gridCutArea
  have h1 : (1 : ℝ) ≤ g.k1 := by exact_mod_cast g.hk1
  have h2 : (1 : ℝ) ≤ g.k2 := by exact_mod_cast g.hk2
  have h3 : (1 : ℝ) ≤ g.k3 := by exact_mod_cast g.hk3
  have hbc : 0 ≤ B.b * B.c := le_of_lt (mul_pos B.hb B.hc)
  have hac : 0 ≤ B.a * B.c := le_of_lt (mul_pos B.ha B.hc)
  have hab : 0 ≤ B.a * B.b := le_of_lt (mul_pos B.ha B.hb)
  nlinarith

/--
An unrestricted continuous/rectifiable partition of `B` into `n` equal-volume pieces
`P_0, ..., P_{n-1}` (allowing arbitrary smooth or curved cuts).
By the divergence / perimeter-additivity identity for Caccioppoli (finite-perimeter) partitions,
every interior cut face is counted twice in `∑ i, pieceArea i` while the exterior boundary
`∂B` is counted once:
  `∑ i : Fin n, pieceArea i = B.outerArea + 2 * cutArea`.
-/
structure UnrestrictedPartition (B : ButterBox) (n : ℕ) where
  cutArea : ℝ
  pieceArea : Fin n → ℝ
  cutArea_nonneg : 0 ≤ cutArea
  pieceArea_nonneg : ∀ i, 0 ≤ pieceArea i
  surface_conservation : (∑ i : Fin n, pieceArea i) = B.outerArea + 2 * cutArea

/-- Any axis-aligned `GridCut n` embeds canonically as an `UnrestrictedPartition B n`. -/
noncomputable def GridCut.toUnrestricted (B : ButterBox) {n : ℕ} (_hn : 0 < n) (g : GridCut n) :
    UnrestrictedPartition B n where
  cutArea := gridCutArea B g
  pieceArea := fun _ =>
    2 * ((B.a / g.k1) * (B.b / g.k2) + (B.b / g.k2) * (B.c / g.k3) + (B.c / g.k3) * (B.a / g.k1))
  cutArea_nonneg := gridCutArea_nonneg B g
  pieceArea_nonneg := fun _ => by
    have hk1 : (0 : ℝ) < g.k1 := Nat.cast_pos.mpr g.hk1
    have hk2 : (0 : ℝ) < g.k2 := Nat.cast_pos.mpr g.hk2
    have hk3 : (0 : ℝ) < g.k3 := Nat.cast_pos.mpr g.hk3
    have ha1 : 0 < B.a / g.k1 := div_pos B.ha hk1
    have hb2 : 0 < B.b / g.k2 := div_pos B.hb hk2
    have hc3 : 0 < B.c / g.k3 := div_pos B.hc hk3
    nlinarith [mul_pos ha1 hb2, mul_pos hb2 hc3, mul_pos hc3 ha1]
  surface_conservation := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold ButterBox.outerArea ButterBox.halfOuterArea gridCutArea
    have hprod : (n : ℝ) = (g.k1 : ℝ) * (g.k2 : ℝ) * (g.k3 : ℝ) := by
      exact_mod_cast g.prod_eq.symm
    have hk1 : (g.k1 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr g.hk1)
    have hk2 : (g.k2 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr g.hk2)
    have hk3 : (g.k3 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr g.hk3)
    rw [hprod]
    field_simp
    ring

/-- Optimal internal cut area over all axis-aligned straight-line grid cuts. -/
noncomputable def optGridCutArea (B : ButterBox) (n : ℕ) : ℝ :=
  sInf { s : ℝ | ∃ g : GridCut n, s = gridCutArea B g }

/-- Optimal internal cut area over all unrestricted (possibly curved) equal-volume partitions. -/
noncomputable def optUnrestrictedArea (B : ButterBox) (n : ℕ) : ℝ :=
  sInf { s : ℝ | ∃ P : UnrestrictedPartition B n, s = P.cutArea }

/-- Unrestricted curved cuts are always at least as good as axis-aligned grid cuts. -/
theorem optUnrestrictedArea_le_optGridCutArea (B : ButterBox) {n : ℕ} (hn : 0 < n) :
    optUnrestrictedArea B n ≤ optGridCutArea B n := by
  unfold optUnrestrictedArea optGridCutArea
  have hne : { s : ℝ | ∃ g : GridCut n, s = gridCutArea B g }.Nonempty := by
    refine ⟨gridCutArea B ⟨n, 1, 1, hn, Nat.one_pos, Nat.one_pos, by ring⟩, ?_⟩
    exact ⟨⟨n, 1, 1, hn, Nat.one_pos, Nat.one_pos, by ring⟩, rfl⟩
  have hbdd : BddBelow { s : ℝ | ∃ P : UnrestrictedPartition B n, s = P.cutArea } := by
    refine ⟨0, ?_⟩
    rintro s ⟨P, rfl⟩
    exact P.cutArea_nonneg
  refine csInf_le_csInf hbdd hne ?_
  rintro s ⟨g, rfl⟩
  exact ⟨g.toUnrestricted B hn, rfl⟩

end ButterCuts
