import MathCS.OEIS.A085794.Base

namespace A085794

/-! ### Boundary-Blocking Certificate Theorem (for Fast Fixed-N Certification) -/

def Concat (w : List (Fin 3)) (Z : Nat → Fin 3) : Nat → Fin 3 :=
  fun i => if h : i < w.length then w[i]'h else Z (i - w.length)

def AvoidsTriple (Z : Nat → Fin 3) (a b c : Fin 3) : Prop :=
  ∀ i, ¬ (Z i = a ∧ Z (i + 1) = b ∧ Z (i + 2) = c)

def PrefixSquareFree (S : Nat → Fin 3) (L : Nat) : Prop :=
  ∀ i p, i + 2 * p ≤ L → p > 0 → ∃ k < p, S (i + k) ≠ S (i + p + k)

theorem boundary_blocking_sound
    (w : List (Fin 3)) (Z : Nat → Fin 3) (a b : Fin 3)
    (hwPos : w.length > 0)
    (hwLast : w[w.length - 1]'(by omega) = a)
    (hZsf : SquareFree Z)
    (hZavoid : AvoidsTriple Z a b a)
    (hZ0 : Z 0 = b)
    (hZ1 : Z 1 = a)
    (hPref : PrefixSquareFree (Concat w Z) (2 * w.length + 2)) :
    SquareFree (Concat w Z) := by
  intro i p hp
  by_cases h1 : i + 2 * p ≤ 2 * w.length + 2
  · exact hPref i p h1 hp
  · by_cases h2 : i ≥ w.length
    · rcases hZsf (i - w.length) p hp with ⟨k, hk, hne⟩
      refine ⟨k, hk, ?_⟩
      simp only [Concat]
      have hi1 : ¬ (i + k < w.length) := by omega
      have hi2 : ¬ (i + p + k < w.length) := by omega
      simp only [dite_eq_right hi1, dite_eq_right hi2]
      have e1 : i + k - w.length = i - w.length + k := by omega
      have e2 : i + p + k - w.length = i - w.length + p + k := by omega
      rw [e1, e2]; exact hne
    · apply Classical.byContradiction
      intro hNoDiff
      have hSq : ∀ k < p, Concat w Z (i + k) = Concat w Z (i + p + k) := by
        intro k hk; apply Classical.byContradiction; intro hne; exact hNoDiff ⟨k, hk, hne⟩
      have hMid : i + p ≥ w.length + 2 := by omega
      let k0 := (w.length - 1) - i
      let k1 := w.length - i
      let k2 := (w.length + 1) - i
      let j := i + p + k0 - w.length
      have hL0 : Concat w Z (i + k0) = a := by
        have e : i + k0 = w.length - 1 := by omega
        rw [e]; simp only [Concat, dite_eq_left (by omega : w.length - 1 < w.length)]; exact hwLast
      have hL1 : Concat w Z (i + k1) = b := by
        have e : i + k1 = w.length := by omega
        rw [e]; simp only [Concat, dite_eq_right (by omega : ¬ w.length < w.length), Nat.sub_self]; exact hZ0
      have hL2 : Concat w Z (i + k2) = a := by
        have e : i + k2 = w.length + 1 := by omega
        rw [e]; simp only [Concat, dite_eq_right (by omega : ¬ w.length + 1 < w.length)]
        have sub1 : w.length + 1 - w.length = 1 := by omega
        rw [sub1]; exact hZ1
      have hR0 : Z j = a := by
        have := hSq k0 (by omega); rw [hL0] at this
        simp only [Concat, dite_eq_right (by omega : ¬ i + p + k0 < w.length)] at this
        exact this.symm
      have hR1 : Z (j + 1) = b := by
        have := hSq k1 (by omega); rw [hL1] at this
        simp only [Concat, dite_eq_right (by omega : ¬ i + p + k1 < w.length)] at this
        have ej : i + p + k1 - w.length = j + 1 := by omega
        rw [ej] at this; exact this.symm
      have hR2 : Z (j + 2) = a := by
        have := hSq k2 (by omega); rw [hL2] at this
        simp only [Concat, dite_eq_right (by omega : ¬ i + p + k2 < w.length)] at this
        have ej : i + p + k2 - w.length = j + 2 := by omega
        rw [ej] at this; exact this.symm
      exact hZavoid j ⟨hR0, hR1, hR2⟩

/-
  Stage 3 (Part 1): Computable Bounded-Extendability Decider & Shelton–Soni Framework.

  Everything in this file is axiom-free and sorry-free:
    1. Finite square-free predicate `FinSquareFree` with a computable `Decidable` instance.
    2. Bounded extendability `ExtendableBy u d` with a computable `Decidable` instance.
    3. Proof (`computable_A085794_of_extendability_bound`) that ANY computable bound
       `B : Nat → Nat` satisfying Shelton & Soni's criterion
       `∀ u, InfinitelyExtendable u ↔ ExtendableBy u (B u.length)`
       immediately produces a *computable*, total, axiom-free `Nat → Fin 3`
       proved to satisfy `IsA085794`.
    4. Core fixing-block definitions (Shelton 1981) and elementary tree lemmas.
-/



/-! ### 1. Computable Finite Square-Freeness -/

/-- A finite list `u` is square-free if no contiguous block `x · x` occurs in `u`. -/
def FinSquareFree (u : List (Fin 3)) : Prop :=
  ∀ i p, p > 0 → ∀ (_hle : i + 2 * p ≤ u.length),
    ∃ k, ∃ (_hk : k < p), u[i + k]'(by omega) ≠ u[i + p + k]'(by omega)

/-- Computable boolean checker for `FinSquareFree`. -/
def checkFinSquareFree (u : List (Fin 3)) : Bool :=
  (List.range u.length).all fun i =>
    (List.range u.length).all fun p =>
      if h : p > 0 ∧ i + 2 * p ≤ u.length then
        (List.range p).any fun k =>
          if hk : k < p then u[i + k]'(by omega) != u[i + p + k]'(by omega)
          else false
      else true

theorem checkFinSquareFree_iff (u : List (Fin 3)) :
    checkFinSquareFree u = true ↔ FinSquareFree u := by
  unfold checkFinSquareFree FinSquareFree
  constructor
  · intro h i p hp hle
    have hi : i < u.length := by omega
    have hp' : p < u.length := by omega
    have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    have h2 := List.all_eq_true.mp h1 p (List.mem_range.mpr hp')
    rw [dite_eq_left (And.intro hp hle)] at h2
    obtain ⟨k, hkmem, hne⟩ := List.any_eq_true.mp h2
    have hk : k < p := List.mem_range.mp hkmem
    refine ⟨k, hk, ?_⟩
    simp only [dite_eq_left hk, bne_iff_ne, ne_eq] at hne
    exact hne
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    intro p _
    by_cases hc : p > 0 ∧ i + 2 * p ≤ u.length
    · rw [dite_eq_left hc, List.any_eq_true]
      obtain ⟨k, hk, hne⟩ := h i p hc.1 hc.2
      refine ⟨k, List.mem_range.mpr hk, ?_⟩
      simp only [dite_eq_left hk, bne_iff_ne, ne_eq]
      exact hne
    · rw [dite_eq_right hc]

instance decFinSquareFree (u : List (Fin 3)) : Decidable (FinSquareFree u) :=
  decidable_of_iff (checkFinSquareFree u = true) (checkFinSquareFree_iff u)

/-! ### 2. Computable Bounded Extendability (`ExtendableBy u d`) -/

/-- `u` can be extended by `d` more letters to a finite square-free word. -/
def ExtendableBy : List (Fin 3) → Nat → Prop
  | u, 0     => FinSquareFree u
  | u, d + 1 =>
    ExtendableBy (u ++ [⟨0, by decide⟩]) d ∨
    ExtendableBy (u ++ [⟨1, by decide⟩]) d ∨
    ExtendableBy (u ++ [⟨2, by decide⟩]) d

/-- Computable `Decidable` instance for `ExtendableBy u d`. -/
instance decExtendableBy : ∀ (u : List (Fin 3)) (d : Nat), Decidable (ExtendableBy u d)
  | u, 0     => decFinSquareFree u
  | u, d + 1 =>
    @instDecidableOr _ _ (decExtendableBy (u ++ [⟨0, by decide⟩]) d)
      (@instDecidableOr _ _ (decExtendableBy (u ++ [⟨1, by decide⟩]) d)
        (decExtendableBy (u ++ [⟨2, by decide⟩]) d))

/-- Easy direction: any infinitely extendable word is extendable by any finite `d`. -/
theorem infinitelyExtendable_imp_extendableBy (u : List (Fin 3)) (d : Nat) :
    InfinitelyExtendable u → ExtendableBy u d := by
  induction d generalizing u with
  | zero =>
    rintro ⟨w, hwsf, hwpref⟩ i p hp hle
    rcases hwsf i p hp with ⟨k, hk, hne⟩
    refine ⟨k, hk, ?_⟩
    rw [← hwpref (i + k) (by omega), ← hwpref (i + p + k) (by omega)]
    exact hne
  | succ d ih =>
    rintro ⟨w, hwsf, hwpref⟩
    have hExtNext : InfinitelyExtendable (u ++ [w u.length]) := by
      refine ⟨w, hwsf, ?_⟩
      intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hku : k < u.length
      · rw [List.getElem_append_left hku]; exact hwpref k hku
      · have hkeq : k = u.length := by omega
        subst hkeq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
    have hlt := (w u.length).isLt
    match hval : (w u.length).val with
    | 0 =>
      have h0 : w u.length = ⟨0, by decide⟩ := Fin.ext hval
      rw [h0] at hExtNext; left; exact ih _ hExtNext
    | 1 =>
      have h1 : w u.length = ⟨1, by decide⟩ := Fin.ext hval
      rw [h1] at hExtNext; right; left; exact ih _ hExtNext
    | 2 =>
      have h2 : w u.length = ⟨2, by decide⟩ := Fin.ext hval
      rw [h2] at hExtNext; right; right; exact ih _ hExtNext
    | _ + 3 => omega

/-! ### 3. Reduction from Shelton–Soni Bound to Computable, Axiom-Free `IsA085794` -/

/--
  Given a computable bound `B : Nat → Nat` satisfying Shelton & Soni's theorem
  (`ExtendableBy u (B u.length) → InfinitelyExtendable u`), we immediately obtain
  a computable `DecidablePred InfinitelyExtendable` and a computable, total,
  axiom-free `Nat → Fin 3` proved to satisfy `IsA085794`.
-/
@[instance_reducible] def decInfinitelyExtendableOfBound
    (B : Nat → Nat)
    (hBound : ∀ u : List (Fin 3), ExtendableBy u (B u.length) → InfinitelyExtendable u) :
    DecidablePred InfinitelyExtendable := fun u =>
  decidable_of_iff (ExtendableBy u (B u.length))
    ⟨hBound u, infinitelyExtendable_imp_extendableBy u (B u.length)⟩

def a085794ComputableOfBound
    (B : Nat → Nat)
    (hBound : ∀ u : List (Fin 3), ExtendableBy u (B u.length) → InfinitelyExtendable u) :
    Nat → Fin 3 :=
  a085794From (decInfinitelyExtendableOfBound B hBound)

theorem a085794ComputableOfBound_is_A085794
    (B : Nat → Nat)
    (hBound : ∀ u : List (Fin 3), ExtendableBy u (B u.length) → InfinitelyExtendable u) :
    IsA085794 (a085794ComputableOfBound B hBound) :=
  a085794From_is_A085794 _

/-! ### 4. Shelton & Soni (1981–1982) Fixing-Block Foundations -/

/-- A square-free word `u` has a *forced* next letter `c` if `u ++ [c]` is the only square-free 1-letter extension. -/
def IsForcedExtension (u : List (Fin 3)) (c : Fin 3) : Prop :=
  FinSquareFree (u ++ [c]) ∧ ∀ c' : Fin 3, FinSquareFree (u ++ [c']) → c' = c

/-- A square-free word `u` is a *branching node* if it has two distinct square-free 1-letter extensions. -/
def IsBranchingNode (u : List (Fin 3)) : Prop :=
  ∃ c₁ c₂ : Fin 3, c₁ ≠ c₂ ∧ FinSquareFree (u ++ [c₁]) ∧ FinSquareFree (u ++ [c₂])

/--
  Elementary branching lemma: every non-empty ternary square-free word has at most
  two square-free 1-letter extensions (repeating the last letter creates a length-2 square).
-/
theorem last_letter_forbidden (u : List (Fin 3)) (hu : u.length > 0) :
    ¬ FinSquareFree (u ++ [u[u.length - 1]'(by omega)]) := by
  intro hsf
  have h := hsf (u.length - 1) 1 (by omega) (by simp; omega)
  rcases h with ⟨k, hk, hne⟩
  have hk0 : k = 0 := by omega
  subst hk0
  have h1 : (u ++ [u[u.length - 1]'(by omega)])[u.length - 1]'(by simp; omega) =
            u[u.length - 1]'(by omega) :=
    List.getElem_append_left (by omega)
  have h2 : (u ++ [u[u.length - 1]'(by omega)])[u.length - 1 + 1]'(by simp; omega) =
            u[u.length - 1]'(by omega) := by
    have e : u.length - 1 + 1 = u.length := by omega
    simp [e]
  simp only [Nat.add_zero] at hne
  rw [h1, h2] at hne
  exact hne rfl

/-
  Remaining Stage 3 Roadmap (Shelton & Soni, J. Reine Angew. Math. 321, 327, 330):
    - Part 2 (Fixing Blocks): Define a fixing block of period `p` blocking letter `b`
      after `u`, and prove Shelton's disjointness/separation inequality for two fixing
      blocks of comparable periods `[p, 2p]`.
    - Part 3 (Density Bound): Prove that on any square-free path of length `L`, the
      number of positions forced by fixing blocks of period `≥ p₀` is bounded by
      `c · L` with `c < 1`, yielding a positive lower density of branching nodes.
    - Part 4 (Shelton–Soni Extendability Bound): Deduce an explicit `K` such that
      `B(n) = K * n * Nat.sqrt n + K` satisfies
      `∀ u, ExtendableBy u (B u.length) → InfinitelyExtendable u`,
      and instantiate `a085794ComputableOfBound B hBound`.
-/

/-! ### 5. Stage 3 Part 2: Fixing Blocks & Shelton's Same-Period Separation Theorem -/

/--
  `FixesLetter u b p` means `u` is square-free and appending `b` creates a square
  of half-length `p > 0` at the end of `u ++ [b]` (a *fixing block* of period `p`
  blocking `b` at position `u.length`).
-/
def FixesLetter (u : List (Fin 3)) (b : Fin 3) (p : Nat) : Prop :=
  FinSquareFree u ∧
  p > 0 ∧
  2 * p ≤ u.length + 1 ∧
  ∀ k (hk : k < p) (hb : 2 * p ≤ u.length + 1),
    (u ++ [b])[u.length + 1 - 2 * p + k]'(by simp; omega) =
    (u ++ [b])[u.length + 1 - p + k]'(by simp; omega)

/-- A fixing block of period `p` blocking `b` forces `u[|u| - p] = b`. -/
theorem fixesLetter_last_eq {u : List (Fin 3)} {b : Fin 3} {p : Nat}
    (h : FixesLetter u b p) :
    u[u.length - p]'(by rcases h with ⟨_, hp, hlen, _⟩; omega) = b := by
  rcases h with ⟨_, hp, hlen, hsq⟩
  have hk := hsq (p - 1) (by omega) (by omega)
  have eL : u.length + 1 - 2 * p + (p - 1) = u.length - p := by omega
  have eR : u.length + 1 - p + (p - 1) = u.length := by omega
  have hL : (u ++ [b])[u.length + 1 - 2 * p + (p - 1)]'(by simp; omega) =
            u[u.length - p]'(by omega) := by
    have hlt : u.length + 1 - 2 * p + (p - 1) < u.length := by omega
    rw [List.getElem_append_left hlt]
    congr 1
  have hR : (u ++ [b])[u.length + 1 - p + (p - 1)]'(by simp; omega) = b := by
    have hge : u.length ≤ u.length + 1 - p + (p - 1) := by omega
    rw [List.getElem_append_right hge]
    simp [eR]
  rw [hL, hR] at hk
  exact hk

/-- A fixing block of period `p` forces a periodic suffix of length `2p - 1` in `u`. -/
theorem fixesLetter_periodic_suffix {u : List (Fin 3)} {b : Fin 3} {p : Nat}
    (h : FixesLetter u b p) (k : Nat) (hk : k < p - 1) :
    u[u.length + 1 - 2 * p + k]'(by rcases h with ⟨_, hp, hlen, _⟩; omega) =
    u[u.length + 1 - p + k]'(by rcases h with ⟨_, hp, hlen, _⟩; omega) := by
  rcases h with ⟨_, hp, hlen, hsq⟩
  have hEq := hsq k (by omega) (by omega)
  have hlt1 : u.length + 1 - 2 * p + k < u.length := by omega
  have hlt2 : u.length + 1 - p + k < u.length := by omega
  rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2] at hEq
  exact hEq

/-- In any finite square-free word `w`, a letter `b` blocked at position `i < |w|` cannot equal `w[i]`. -/
theorem fixesLetter_ne_next {w : List (Fin 3)} {i : Nat} {b : Fin 3} {p : Nat}
    (hwsf : FinSquareFree w) (hi : i < w.length)
    (hfix : FixesLetter (w.take i) b p) :
    w[i]'hi ≠ b := by
  intro heq
  rcases hfix with ⟨_, hp, hlen, hsq⟩
  have htakeLen : (w.take i).length = i := List.length_take_of_le (by omega)
  have hmin : min i w.length = i := Nat.min_eq_left (by omega)
  rw [htakeLen] at hlen
  have hNoSq := hwsf (i + 1 - 2 * p) p hp (by omega)
  rcases hNoSq with ⟨k, hk, hne⟩
  apply hne
  have hEq := hsq k hk (by omega)
  by_cases hklast : k < p - 1
  · have hlt1 : (w.take i).length + 1 - 2 * p + k < (w.take i).length := by omega
    have hlt2 : (w.take i).length + 1 - p + k < (w.take i).length := by omega
    rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2] at hEq
    rw [List.getElem_take, List.getElem_take] at hEq
    try simp only [htakeLen] at hEq
    exact hEq.trans (by congr 1 <;> omega)
  · have hkeq : k = p - 1 := by omega
    subst hkeq
    have hlt1 : (w.take i).length + 1 - 2 * p + (p - 1) < (w.take i).length := by omega
    have hge2 : (w.take i).length ≤ (w.take i).length + 1 - p + (p - 1) := by omega
    rw [List.getElem_append_left hlt1, List.getElem_append_right hge2, List.getElem_take] at hEq
    have e1 : (w.take i).length + 1 - 2 * p + (p - 1) = i + 1 - 2 * p + (p - 1) := by omega
    have e2 : i + 1 - 2 * p + p + (p - 1) = i := by omega
    have e3 : (w.take i).length + 1 - p + (p - 1) - (w.take i).length = 0 := by omega
    simp only [e3, List.getElem_singleton] at hEq
    have hL : w[i + 1 - 2 * p + (p - 1)]'(by omega) = b := by simpa [e1, hmin] using hEq
    have hR : w[i + 1 - 2 * p + p + (p - 1)]'(by omega) = b := by simpa [e2] using heq
    rw [hL, hR]

/-- If `u` is square-free and `u ++ [b]` is not square-free, then `b` is blocked by some fixing block. -/
theorem not_finSquareFree_append_imp_fixesLetter {u : List (Fin 3)} {b : Fin 3}
    (hu : FinSquareFree u) (hnot : ¬ FinSquareFree (u ++ [b])) :
    ∃ p, FixesLetter u b p := by
  have hEx : ∃ i p, p > 0 ∧ i + 2 * p ≤ (u ++ [b]).length ∧
      ∀ k (hk : k < p) (_hb : i + 2 * p ≤ (u ++ [b]).length),
        (u ++ [b])[i + k]'(by omega) = (u ++ [b])[i + p + k]'(by omega) := by
    apply Classical.byContradiction
    intro hNo
    apply hnot
    intro i p hp hle
    apply Classical.byContradiction
    intro hNoDiff
    apply hNo
    refine ⟨i, p, hp, hle, fun k hk _ => ?_⟩
    apply Classical.byContradiction
    intro hne
    exact hNoDiff ⟨k, hk, hne⟩
  rcases hEx with ⟨i, p, hp, hle, hsq⟩
  have hlen : (u ++ [b]).length = u.length + 1 := by simp
  -- The square must end at the newly appended letter `b`, otherwise it already lay inside `u`
  have hend : i + 2 * p = u.length + 1 := by
    by_cases hlt : i + 2 * p ≤ u.length
    · exfalso
      rcases hu i p hp hlt with ⟨k, hk, hne⟩
      have hEq := hsq k hk hle
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hEq
      exact hne hEq
    · omega
  refine ⟨p, hu, hp, by omega, ?_⟩
  intro k hk _hb
  have e1 : u.length + 1 - 2 * p + k = i + k := by omega
  have e2 : u.length + 1 - p + k = i + p + k := by omega
  simpa [e1, e2] using hsq k hk hle

/-- Any fixing block blocking a letter `b ≠ u[|u| - 1]` has period `p ≥ 2`. -/
theorem fixesLetter_period_ge_two {u : List (Fin 3)} {b : Fin 3} {p : Nat}
    (hu : u.length > 0) (hne : b ≠ u[u.length - 1]'(by omega))
    (hfix : FixesLetter u b p) : p ≥ 2 := by
  have hp := hfix.2.1
  by_cases hp1 : p = 1
  · subst hp1
    have hEq := fixesLetter_last_eq hfix
    exact False.elim (hne hEq.symm)
  · omega

/--
  **Shelton's Same-Period Separation Theorem (Paper I):**
  In any finite square-free word `w`, if two positions `i₁ < i₂ < |w|` are both
  blocked by fixing blocks of the *same* period `p`, then `i₂ - i₁ ≥ p`.
-/
theorem same_period_fixing_separation
    {w : List (Fin 3)} (hwsf : FinSquareFree w)
    {i₁ i₂ p : Nat} {b₁ b₂ : Fin 3}
    (hlt : i₁ < i₂) (hi₂ : i₂ < w.length)
    (hfix₁ : FixesLetter (w.take i₁) b₁ p)
    (hfix₂ : FixesLetter (w.take i₂) b₂ p) :
    i₂ - i₁ ≥ p := by
  refine Classical.byContradiction fun hclose => ?_
  have hd1 : 1 ≤ i₂ - i₁ := by omega
  have hd2 : i₂ - i₁ ≤ p - 1 := by omega
  have htake₁ : (w.take i₁).length = i₁ := List.length_take_of_le (by omega)
  have htake₂ : (w.take i₂).length = i₂ := List.length_take_of_le (by omega)
  -- From `hfix₁`, `w[i₁ - p] = b₁` while `w[i₁] ≠ b₁`, so `w[i₁ - p] ≠ w[i₁]`
  have hNe : w[i₁]'(by omega) ≠ b₁ := fixesLetter_ne_next hwsf (by omega) hfix₁
  have hLast₁ : w[i₁ - p]'(by omega) = b₁ := by
    have h := fixesLetter_last_eq hfix₁
    rw [List.getElem_take] at h
    simpa [htake₁] using h
  -- From `hfix₂`, evaluating its periodic suffix at `k = p - 1 - (i₂ - i₁)` forces `w[i₁ - p] = w[i₁]`
  let k := p - 1 - (i₂ - i₁)
  have hk : k < p - 1 := by omega
  have hPer := fixesLetter_periodic_suffix hfix₂ k hk
  rw [List.getElem_take, List.getElem_take] at hPer
  have hmin2 : min i₂ w.length = i₂ := Nat.min_eq_left (by omega)
  have eL : i₂ + 1 - 2 * p + k = i₁ - p := by
    have hp := hfix₁.2.2.1; rw [htake₁] at hp; omega
  have eR : i₂ + 1 - p + k = i₁ := by
    have hp := hfix₁.2.2.1; rw [htake₁] at hp; omega
  have hEq : w[i₁ - p]'(by omega) = w[i₁]'(by omega) := by
    try simp only [htake₂] at hPer
    simp only [eL, eR] at hPer
    exact hPer
  rw [hLast₁] at hEq
  exact hNe hEq.symm

/-! ### 6. Stage 3 Part 3: Two-Period Length Bound & Comparable-Period Separation -/

/-- `w` has period `p` on the half-open interval `[L, R)` (with `R ≤ w.length`). -/
def HasPeriodOn (w : List (Fin 3)) (L R p : Nat) : Prop :=
  ∃ (_hR : R ≤ w.length), ∀ x, L ≤ x → ∀ (_hxr : x + p < R),
    w[x]'(by omega) = w[x + p]'(by omega)

theorem hpo_len {w : List (Fin 3)} {L R p : Nat} (h : HasPeriodOn w L R p) : R ≤ w.length := by
  obtain ⟨hR, _⟩ := h
  exact hR

theorem hpo_app {w : List (Fin 3)} {L R p : Nat} (hR : R ≤ w.length)
    (h : HasPeriodOn w L R p) (x : Nat) (hx : L ≤ x) (hxr : x + p < R) :
    w[x]'(by omega) = w[x + p]'(by omega) := by
  obtain ⟨_, hper⟩ := h
  exact hper x hx hxr

/-- Sub-interval monotonicity of `HasPeriodOn`. -/
theorem hasPeriodOn_sub {w : List (Fin 3)} {L R L' R' p : Nat}
    (h : HasPeriodOn w L R p) (hL : L ≤ L') (hR : R' ≤ R) :
    HasPeriodOn w L' R' p :=
  by
    obtain ⟨_, hper⟩ := h
    exact ⟨by omega, fun x hx hxr => hper x (by omega) (by omega)⟩

/-- In a square-free word `w`, any interval `[L, R)` of period `p > 0` has length `< 2 * p`. -/
theorem period_len_lt_two_mul {w : List (Fin 3)} {L R p : Nat}
    (hwsf : FinSquareFree w) (hp : p > 0) (hper : HasPeriodOn w L R p) :
    R - L < 2 * p := by
  refine Classical.byContradiction fun hge => ?_
  have hle : L + 2 * p ≤ w.length := by have := hpo_len hper; omega
  rcases hwsf L p hp hle with ⟨k, hk, hne⟩
  have hk' := hpo_app (hpo_len hper) hper (L + k) (by omega) (by omega)
  simp only [show L + k + p = L + p + k by omega] at hk'
  exact hne hk'

/--
  If `w` has periods `p` and `q` (with `0 < p < q`) on `[L, R)`,
  then `w` has period `q - p` on the shifted interval `[L + p, R)`.
-/
theorem period_sub_of_two_periods {w : List (Fin 3)} {L R p q : Nat}
    (hp : p > 0) (hpq : p < q)
    (hperP : HasPeriodOn w L R p)
    (hperQ : HasPeriodOn w L R q) :
    HasPeriodOn w (L + p) R (q - p) := by
  refine ⟨hperP.1, ?_⟩
  intro x hx hxr
  have h1 : w[x - p]'(by have := hperP.1; omega) = w[x]'(by have := hperP.1; omega) := by
    have h := hperP.2 (x - p) (by omega) (by omega)
    have e : x - p + p = x := by omega
    simpa [e] using h
  have h2 : w[x - p]'(by have := hperQ.1; omega) = w[x + (q - p)]'(by have := hperQ.1; omega) := by
    have h := hperQ.2 (x - p) (by omega) (by omega)
    have e : x - p + q = x + (q - p) := by omega
    simpa [e] using h
  rw [← h1, h2]

/--
  **Square-Free Two-Period Length Bound:**
  If a finite square-free word `w` has both period `p` and period `q` (`0 < p < q`)
  on an interval `[L, R)`, then `R - L < 2 * q - p`.
-/
theorem two_periods_len_lt {w : List (Fin 3)} {L R p q : Nat}
    (hwsf : FinSquareFree w) (hp : p > 0) (hpq : p < q)
    (hperP : HasPeriodOn w L R p)
    (hperQ : HasPeriodOn w L R q) :
    R - L < 2 * q - p := by
  have hsub := period_sub_of_two_periods hp hpq hperP hperQ
  have hlt := period_len_lt_two_mul hwsf (show q - p > 0 by omega) hsub
  omega

/-- A fixing block `FixesLetter (w.take i) b p` induces `HasPeriodOn w (i + 1 - 2 * p) i p`. -/
theorem fixesLetter_hasPeriodOn {w : List (Fin 3)} {i p : Nat} {b : Fin 3}
    (hi : i ≤ w.length) (hfix : FixesLetter (w.take i) b p) :
    HasPeriodOn w (i + 1 - 2 * p) i p := by
  have htake : (w.take i).length = i := List.length_take_of_le hi
  have hlen : 2 * p ≤ i + 1 := by have := hfix.2.2.1; rw [htake] at this; exact this
  refine ⟨hi, ?_⟩
  intro x hx hxr
  let k := x - (i + 1 - 2 * p)
  have hk : k < p - 1 := by omega
  have hper := fixesLetter_periodic_suffix hfix k hk
  have hmin : min i w.length = i := Nat.min_eq_left hi
  rw [List.getElem_take, List.getElem_take] at hper
  have e1 : i + 1 - 2 * p + k = x := by omega
  have e2 : i + 1 - p + k = x + p := by omega
  try simp only [htake] at hper
  try simp only [e1, e2] at hper
  exact hper

/--
  **Shelton's Comparable-Period Separation Theorem:**
  In any finite square-free word `w`, if positions `i₁ < i₂ < |w|` are fixed by
  fixing blocks of periods `p ≤ q` with `2 * q < 3 * p`, then `i₂ - i₁ ≥ p`.
-/
theorem comparable_period_fixing_separation
    {w : List (Fin 3)} (hwsf : FinSquareFree w)
    {i₁ i₂ p q : Nat} {b₁ b₂ : Fin 3}
    (hlt : i₁ < i₂) (hi₂ : i₂ < w.length)
    (hpq : p ≤ q) (hcomp : 2 * q < 3 * p)
    (hfix₁ : FixesLetter (w.take i₁) b₁ p)
    (hfix₂ : FixesLetter (w.take i₂) b₂ q) :
    i₂ - i₁ ≥ p := by
  by_cases heq : p = q
  · subst heq
    exact same_period_fixing_separation hwsf hlt hi₂ hfix₁ hfix₂
  · have hltPQ : p < q := by omega
    have hp : p > 0 := hfix₁.2.1
    have htake₁ : (w.take i₁).length = i₁ := List.length_take_of_le (by omega)
    have htake₂ : (w.take i₂).length = i₂ := List.length_take_of_le (by omega)
    have hlen₁ : 2 * p ≤ i₁ + 1 := by have := hfix₁.2.2.1; rw [htake₁] at this; exact this
    have hlen₂ : 2 * q ≤ i₂ + 1 := by have := hfix₂.2.2.1; rw [htake₂] at this; exact this
    have hP := fixesLetter_hasPeriodOn (by omega : i₁ ≤ w.length) hfix₁
    have hQ := fixesLetter_hasPeriodOn (by omega : i₂ ≤ w.length) hfix₂
    let L := max (i₁ + 1 - 2 * p) (i₂ + 1 - 2 * q)
    have hP' : HasPeriodOn w L i₁ p := hasPeriodOn_sub hP (Nat.le_max_left _ _) (Nat.le_refl _)
    have hQ' : HasPeriodOn w L i₁ q := hasPeriodOn_sub hQ (Nat.le_max_right _ _) (by omega)
    have hBound : i₁ - L < 2 * q - p := two_periods_len_lt hwsf hp hltPQ hP' hQ'
    by_cases hmax : i₂ + 1 - 2 * q ≤ i₁ + 1 - 2 * p
    · have hL : L = i₁ + 1 - 2 * p := Nat.max_eq_left hmax
      rw [hL] at hBound
      omega
    · have hL : L = i₂ + 1 - 2 * q := Nat.max_eq_right (by omega)
      rw [hL] at hBound
      omega

/-! ### 7. Stage 3 Part 4: Reverse-Order Separation & Geometric-Band Density Bound -/

/--
  **Reverse-Order Separation Lemma:**
  In any finite square-free word `w`, if `i₁ < i₂ < |w|` are fixed by periods `q < p`,
  then `i₂ - i₁ + 2 * p ≥ 3 * q`.
-/
theorem reverse_period_fixing_separation
    {w : List (Fin 3)} (hwsf : FinSquareFree w)
    {i₁ i₂ p q : Nat} {b₁ b₂ : Fin 3}
    (hlt : i₁ < i₂) (hi₂ : i₂ < w.length)
    (hqp : q < p)
    (hfix₁ : FixesLetter (w.take i₁) b₁ p)
    (hfix₂ : FixesLetter (w.take i₂) b₂ q) :
    i₂ - i₁ + 2 * p ≥ 3 * q := by
  have hq : q > 0 := hfix₂.2.1
  have htake₁ : (w.take i₁).length = i₁ := List.length_take_of_le (by omega)
  have htake₂ : (w.take i₂).length = i₂ := List.length_take_of_le (by omega)
  have hlen₁ : 2 * p ≤ i₁ + 1 := by have := hfix₁.2.2.1; rw [htake₁] at this; exact this
  have hlen₂ : 2 * q ≤ i₂ + 1 := by have := hfix₂.2.2.1; rw [htake₂] at this; exact this
  by_cases hfar : i₁ < i₂ + 1 - q
  · omega
  · have hP := fixesLetter_hasPeriodOn (by omega : i₁ ≤ w.length) hfix₁
    have hQ := fixesLetter_hasPeriodOn (by omega : i₂ ≤ w.length) hfix₂
    let L := i₂ + 1 - 2 * q
    have hLge : i₁ + 1 - 2 * p ≤ L := by omega
    have hP' : HasPeriodOn w L i₁ p := hasPeriodOn_sub hP hLge (Nat.le_refl _)
    have hQ' : HasPeriodOn w L i₁ q := hasPeriodOn_sub hQ (Nat.le_refl _) (by omega)
    have hSub : HasPeriodOn w (L + q) i₁ (p - q) :=
      period_sub_of_two_periods hq hqp hQ' hP'
    have hLenLt : i₁ - (L + q) < 2 * (p - q) :=
      period_len_lt_two_mul hwsf (by omega) hSub
    omega

/--
  **Two-Sided Geometric-Band Separation Theorem:**
  For any `P > 0`, if `i₁ < i₂ < |w|` are fixed by periods `p, q` both in the
  geometric band `[P, 4P/3]` (`P ≤ p ∧ 3 * p ≤ 4 * P` and `P ≤ q ∧ 3 * q ≤ 4 * P`),
  then `3 * (i₂ - i₁) ≥ P`.
-/
theorem band_fixing_separation
    {w : List (Fin 3)} (hwsf : FinSquareFree w)
    {P i₁ i₂ p q : Nat} {b₁ b₂ : Fin 3}
    (hlt : i₁ < i₂) (hi₂ : i₂ < w.length)
    (hpL : P ≤ p) (hpU : 3 * p ≤ 4 * P)
    (hqL : P ≤ q) (hqU : 3 * q ≤ 4 * P)
    (hfix₁ : FixesLetter (w.take i₁) b₁ p)
    (hfix₂ : FixesLetter (w.take i₂) b₂ q) :
    3 * (i₂ - i₁) ≥ P := by
  by_cases hpq : p ≤ q
  · have hcomp : 2 * q < 3 * p := by
      have hpPos : p > 0 := hfix₁.2.1
      omega
    have hsep := comparable_period_fixing_separation hwsf hlt hi₂ hpq hcomp hfix₁ hfix₂
    omega
  · have hqp : q < p := by omega
    have hsep := reverse_period_fixing_separation hwsf hlt hi₂ hqp hfix₁ hfix₂
    omega

/-- Predicate that a list of natural numbers is strictly increasing with scaled gap `3 * (y - x) ≥ P`. -/
def ScaledSpaced (P : Nat) : List Nat → Prop
  | []           => True
  | [_]          => True
  | x :: y :: xs => x < y ∧ 3 * (y - x) ≥ P ∧ ScaledSpaced P (y :: xs)

/-- In a `ScaledSpaced` list, the head is strictly below every later element. -/
theorem scaledSpaced_head_lt (P : Nat) :
    ∀ (y : Nat) (ys : List Nat), ScaledSpaced P (y :: ys) → ∀ z ∈ ys, y < z := by
  intro y ys
  induction ys generalizing y with
  | nil => intro _ z hz; simp at hz
  | cons w ws ih =>
    intro h z hz
    obtain ⟨hyw, _, hrest⟩ := h
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hyw
    · have := ih w hrest z hz
      omega

/-- Elementary telescoping bound for a `ScaledSpaced` list inside `[a, b]`. -/
theorem scaledSpaced_length_bound (P : Nat) :
    ∀ (xs : List Nat) (a b : Nat),
      ScaledSpaced P xs →
      (∀ x ∈ xs, a ≤ x ∧ x ≤ b) →
      (xs.length - 1) * P ≤ 3 * (b - a) := by
  intro xs
  induction xs with
  | nil =>
    intro a b _ _
    simp
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro a b _ _
      simp
    | cons y ys =>
      intro a b hsp hmem
      rcases hsp with ⟨hxy, hgap, hrest⟩
      have hx : a ≤ x ∧ x ≤ b := hmem x (by simp)
      have hy : a ≤ y ∧ y ≤ b := hmem y (by simp)
      have hmem' : ∀ z ∈ y :: ys, y ≤ z ∧ z ≤ b := by
        intro z hz
        have hzb : z ≤ b := (hmem z (List.mem_cons_of_mem x hz)).2
        have hyz : y ≤ z := by
          rcases List.mem_cons.mp hz with hzy | hz'
          · exact hzy ▸ Nat.le_refl _
          · exact Nat.le_of_lt (scaledSpaced_head_lt P y ys hrest z hz')
        exact ⟨hyz, hzb⟩
      have htail := ih y b hrest hmem'
      simp only [List.length_cons] at htail ⊢
      have hmul : (ys.length + 1) * P = ys.length * P + P := Nat.succ_mul ys.length P
      have hsub : ys.length + 1 + 1 - 1 = ys.length + 1 := by omega
      have hsub' : ys.length + 1 - 1 = ys.length := by omega
      rw [hsub, hmul]
      rw [hsub'] at htail
      omega

/--
  **Shelton's Geometric-Band Density Bound:**
  In any window `[a, a + L]` of a finite square-free word `w`, any strictly increasing
  list `xs` of positions (`< |w|`) each fixed by some period in `[P, 4P/3]` satisfies
  `(xs.length - 1) * P ≤ 3 * L`.
-/
theorem band_fixed_positions_count_bound
    {w : List (Fin 3)} (hwsf : FinSquareFree w)
    {P a L : Nat} (xs : List Nat)
    (hinc : xs.Pairwise (· < ·))
    (hwin : ∀ x ∈ xs, a ≤ x ∧ x ≤ a + L ∧ x < w.length)
    (hband : ∀ x ∈ xs, ∃ p b, P ≤ p ∧ 3 * p ≤ 4 * P ∧ FixesLetter (w.take x) b p) :
    (xs.length - 1) * P ≤ 3 * L := by
  have hsp : ScaledSpaced P xs := by
    induction xs with
    | nil => trivial
    | cons x rest ih =>
      cases rest with
      | nil => trivial
      | cons y ys =>
        have hxy : x < y := (List.pairwise_cons.mp hinc).1 y (by simp)
        have hrestInc : (y :: ys).Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
        have hwin' : ∀ z ∈ y :: ys, a ≤ z ∧ z ≤ a + L ∧ z < w.length :=
          fun z hz => hwin z (List.mem_cons_of_mem x hz)
        have hband' : ∀ z ∈ y :: ys, ∃ p b, P ≤ p ∧ 3 * p ≤ 4 * P ∧ FixesLetter (w.take z) b p :=
          fun z hz => hband z (List.mem_cons_of_mem x hz)
        rcases hband x (by simp) with ⟨p, b₁, hpL, hpU, hfix₁⟩
        rcases hband y (by simp) with ⟨q, b₂, hqL, hqU, hfix₂⟩
        have hyLen : y < w.length := (hwin y (by simp)).2.2
        have hgap := band_fixing_separation hwsf hxy hyLen hpL hpU hqL hqU hfix₁ hfix₂
        exact ⟨hxy, hgap, ih hrestInc hwin' hband'⟩
  have hbound := scaledSpaced_length_bound P xs a (a + L) hsp
    (fun x hx => ⟨(hwin x hx).1, (hwin x hx).2.1⟩)
  have e : a + L - a = L := by omega
  rwa [e] at hbound

/-! ### 8. Stage 3 Part 5A: Geometric-Band Covering & Multi-Band Sum Bound -/

/-- Geometric sequence of band lower endpoints `P_0, ⌊4/3 P_0⌋, ⌊4/3 P_1⌋, ...`. -/
def bandP (P₀ : Nat) : Nat → Nat
  | 0     => P₀
  | j + 1 => (4 * bandP P₀ j) / 3

theorem bandP_ge_three {P₀ : Nat} (hP : P₀ ≥ 3) (j : Nat) : bandP P₀ j ≥ 3 := by
  induction j with
  | zero => exact hP
  | succ j ih => unfold bandP; omega

theorem bandP_strict_step {P₀ : Nat} (hP : P₀ ≥ 3) (j : Nat) :
    bandP P₀ j < bandP P₀ (j + 1) := by
  have h3 := bandP_ge_three hP j
  show bandP P₀ j < (4 * bandP P₀ j) / 3
  omega

theorem bandP_ge_add {P₀ : Nat} (hP : P₀ ≥ 3) (j : Nat) : P₀ + j ≤ bandP P₀ j := by
  induction j with
  | zero => simp [bandP]
  | succ j ih =>
    have hstep := bandP_strict_step hP j
    omega

/--
  Every period `p ≥ P₀` (for `P₀ ≥ 3`) lies in some geometric band `[bandP P₀ j, 4/3 · bandP P₀ j]`
  with `j ≤ p`.
-/
theorem bandP_covers {P₀ p : Nat} (hP : P₀ ≥ 3) (hp : P₀ ≤ p) :
    ∃ j ≤ p, bandP P₀ j ≤ p ∧ 3 * p ≤ 4 * bandP P₀ j := by
  have aux : ∀ d j, bandP P₀ j ≤ p → p - bandP P₀ j ≤ d →
      ∃ j' ≤ p, bandP P₀ j' ≤ p ∧ 3 * p ≤ 4 * bandP P₀ j' := by
    intro d
    induction d with
    | zero =>
      intro j hle hd
      have hge := bandP_ge_add hP j
      exact ⟨j, by omega, hle, by omega⟩
    | succ d ih =>
      intro j hle hd
      by_cases hin : 3 * p ≤ 4 * bandP P₀ j
      · have hge := bandP_ge_add hP j
        exact ⟨j, by omega, hle, hin⟩
      · have hnext : bandP P₀ (j + 1) ≤ p := by unfold bandP; omega
        have hstep := bandP_strict_step hP j
        exact ih (j + 1) hnext (by omega)
  exact aux (p - P₀) 0 hp (Nat.le_refl _)

/-- List length bound when every element of `xs` satisfies at least one predicate in `0 .. J - 1`. -/
theorem filter_cover_length_sum {α : Type} (xs : List α) (pred : Nat → α → Bool) :
    ∀ J, (∀ x ∈ xs, ∃ j < J, pred j x = true) →
      xs.length ≤ ((List.range J).map fun j => (xs.filter (pred j)).length).sum := by
  induction xs with
  | nil =>
    intro J _
    simp
  | cons x rest ih =>
    intro J hcov
    have hrest : ∀ y ∈ rest, ∃ j < J, pred j y = true :=
      fun y hy => hcov y (List.mem_cons_of_mem x hy)
    have hIH := ih J hrest
    rcases hcov x (by simp) with ⟨j₀, hj₀, hpx⟩
    have hstep :
        ((List.range J).map fun j => (rest.filter (pred j)).length).sum + 1 ≤
        ((List.range J).map fun j => ((x :: rest).filter (pred j)).length).sum := by
      -- Comparing termwise: every `j` contributes at least as much, and `j₀` contributes `+ 1`
      have hlist : ∀ (js : List Nat), j₀ ∈ js →
          (js.map fun j => (rest.filter (pred j)).length).sum + 1 ≤
          (js.map fun j => ((x :: rest).filter (pred j)).length).sum := by
        intro js
        induction js with
        | nil => intro h; simp at h
        | cons j js ihjs =>
          intro hmem
          simp only [List.map_cons, List.sum_cons]
          have hge_all : ∀ k, (rest.filter (pred k)).length ≤ ((x :: rest).filter (pred k)).length := by
            intro k; simp only [List.filter_cons]; split <;> simp
          have hge_rest : (js.map fun k => (rest.filter (pred k)).length).sum ≤
                          (js.map fun k => ((x :: rest).filter (pred k)).length).sum := by
            clear ihjs hmem
            induction js with
            | nil => simp
            | cons k ks ihks =>
              simp only [List.map_cons, List.sum_cons]
              have := hge_all k; omega
          simp only [List.mem_cons] at hmem
          rcases hmem with hj | htail
          · have hc : ((x :: rest).filter (pred j)).length = (rest.filter (pred j)).length + 1 := by
              rw [← hj]; simp [hpx]
            omega
          · have h1 := hge_all j
            have h2 := ihjs htail
            omega
      exact hlist (List.range J) (List.mem_range.mpr hj₀)
    simp only [List.length_cons]
    omega

/--
  **Multi-Band Fixed-Position Bound (Stage 3 Part 5A):**
  Given a square-free word `w`, a window `[a, a + L]`, a starting period `P₀ ≥ 3`,
  a band count `J`, and a list `xs` of strictly increasing positions in `[a, a + L]`
  covered by bands `0 .. J - 1` via boolean classifiers `inBand j`, the total number
  of positions `xs.length` is bounded by the sum of per-band counts, where each band
  `j` individually obeys `(count_j - 1) * bandP P₀ j ≤ 3 * L`.
-/
theorem multi_band_fixed_positions_bound
    {w : List (Fin 3)} (hwsf : FinSquareFree w)
    {P₀ a L J : Nat} (xs : List Nat) (inBand : Nat → Nat → Bool)
    (hinc : xs.Pairwise (· < ·))
    (hwin : ∀ x ∈ xs, a ≤ x ∧ x ≤ a + L ∧ x < w.length)
    (hcov : ∀ x ∈ xs, ∃ j < J, inBand j x = true)
    (hsound : ∀ j < J, ∀ x ∈ xs, inBand j x = true →
      ∃ p b, bandP P₀ j ≤ p ∧ 3 * p ≤ 4 * bandP P₀ j ∧ FixesLetter (w.take x) b p) :
    xs.length ≤ ((List.range J).map fun j => (xs.filter (inBand j)).length).sum ∧
    ∀ j < J, ((xs.filter (inBand j)).length - 1) * bandP P₀ j ≤ 3 * L := by
  constructor
  · exact filter_cover_length_sum xs inBand J hcov
  · intro j hj
    have hinc_j : (xs.filter (inBand j)).Pairwise (· < ·) := hinc.filter (inBand j)
    have hwin_j : ∀ x ∈ xs.filter (inBand j), a ≤ x ∧ x ≤ a + L ∧ x < w.length := by
      intro x hx; exact hwin x (List.mem_filter.mp hx).1
    have hband_j : ∀ x ∈ xs.filter (inBand j),
        ∃ p b, bandP P₀ j ≤ p ∧ 3 * p ≤ 4 * bandP P₀ j ∧ FixesLetter (w.take x) b p := by
      intro x hx
      have ⟨hmem, hpred⟩ := List.mem_filter.mp hx
      exact hsound j hj x hmem hpred
    exact band_fixed_positions_count_bound hwsf (xs.filter (inBand j)) hinc_j hwin_j hband_j

/-! ### 9. Stage 3 Part 5B: König's Lemma for the Ternary Square-Free Tree & Small-Period Density Goal -/

/-- `FinSquareFree` is downward-closed under prefixes (`u ++ [c]` square-free implies `u` square-free). -/
theorem finSquareFree_of_append {u : List (Fin 3)} {c : Fin 3}
    (h : FinSquareFree (u ++ [c])) : FinSquareFree u := by
  intro i p hp hle
  rcases h i p hp (by simp; omega) with ⟨k, hk, hne⟩
  refine ⟨k, hk, ?_⟩
  rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hne
  exact hne

/-- Monotonicity of `ExtendableBy` in the depth `d`. -/
theorem extendableBy_zero_of : ∀ (d : Nat) (u : List (Fin 3)), ExtendableBy u d → FinSquareFree u
  | 0, _, h => h
  | d + 1, u, h => by
    rcases h with h0 | h1 | h2
    · exact finSquareFree_of_append (extendableBy_zero_of d _ h0)
    · exact finSquareFree_of_append (extendableBy_zero_of d _ h1)
    · exact finSquareFree_of_append (extendableBy_zero_of d _ h2)

theorem extendableBy_mono : ∀ (d₁ d₂ : Nat) (u : List (Fin 3)),
    d₁ ≤ d₂ → ExtendableBy u d₂ → ExtendableBy u d₁ := by
  intro d₁
  induction d₁ with
  | zero =>
    intro d₂ u _ h
    exact extendableBy_zero_of _ _ h
  | succ d₁ ih =>
    intro d₂ u hle h
    cases d₂ with
    | zero => omega
    | succ d₂ =>
      rcases h with h0 | h1 | h2
      · left; exact ih d₂ _ (by omega) h0
      · right; left; exact ih d₂ _ (by omega) h1
      · right; right; exact ih d₂ _ (by omega) h2

/-- A finite word is arbitrarily extendable if it has square-free extensions of every finite depth. -/
def ArbitrarilyExtendable (u : List (Fin 3)) : Prop :=
  ∀ d : Nat, ExtendableBy u d

/-- Every arbitrarily extendable word has an arbitrarily extendable 1-letter child. -/
theorem arbitrarilyExtendable_step {u : List (Fin 3)} (h : ArbitrarilyExtendable u) :
    ArbitrarilyExtendable (u ++ [⟨0, by decide⟩]) ∨
    ArbitrarilyExtendable (u ++ [⟨1, by decide⟩]) ∨
    ArbitrarilyExtendable (u ++ [⟨2, by decide⟩]) := by
  apply Classical.byContradiction
  intro hNo
  have hNot0 : ¬ ArbitrarilyExtendable (u ++ [⟨0, by decide⟩]) := fun h0 => hNo (Or.inl h0)
  have hNot1 : ¬ ArbitrarilyExtendable (u ++ [⟨1, by decide⟩]) := fun h1 => hNo (Or.inr (Or.inl h1))
  have hNot2 : ¬ ArbitrarilyExtendable (u ++ [⟨2, by decide⟩]) := fun h2 => hNo (Or.inr (Or.inr h2))
  have ex0 : ∃ d₀, ¬ ExtendableBy (u ++ [⟨0, by decide⟩]) d₀ :=
    Classical.byContradiction fun hall => hNot0 fun d => Classical.byContradiction fun hn => hall ⟨d, hn⟩
  have ex1 : ∃ d₁, ¬ ExtendableBy (u ++ [⟨1, by decide⟩]) d₁ :=
    Classical.byContradiction fun hall => hNot1 fun d => Classical.byContradiction fun hn => hall ⟨d, hn⟩
  have ex2 : ∃ d₂, ¬ ExtendableBy (u ++ [⟨2, by decide⟩]) d₂ :=
    Classical.byContradiction fun hall => hNot2 fun d => Classical.byContradiction fun hn => hall ⟨d, hn⟩
  rcases ex0 with ⟨d₀, hd₀⟩
  rcases ex1 with ⟨d₁, hd₁⟩
  rcases ex2 with ⟨d₂, hd₂⟩
  let D := max d₀ (max d₁ d₂)
  rcases h (D + 1) with h0 | h1 | h2
  · exact hd₀ (extendableBy_mono d₀ D _ (Nat.le_max_left _ _) h0)
  · exact hd₁ (extendableBy_mono d₁ D _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) h1)
  · exact hd₂ (extendableBy_mono d₂ D _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h2)

open Classical in
/-- Greedy infinite path builder from an arbitrarily extendable root `u` (König's Lemma). -/
noncomputable def konigPrefix (u : List (Fin 3)) : Nat → List (Fin 3)
  | 0     => u
  | n + 1 =>
    let v := konigPrefix u n
    if _ : ArbitrarilyExtendable (v ++ [(⟨0, by decide⟩ : Fin 3)]) then v ++ [(⟨0, by decide⟩ : Fin 3)]
    else if _ : ArbitrarilyExtendable (v ++ [(⟨1, by decide⟩ : Fin 3)]) then v ++ [(⟨1, by decide⟩ : Fin 3)]
    else v ++ [(⟨2, by decide⟩ : Fin 3)]

theorem konigPrefix_len (u : List (Fin 3)) (n : Nat) :
    (konigPrefix u n).length = u.length + n := by
  induction n with
  | zero => simp [konigPrefix]
  | succ n ih =>
    unfold konigPrefix; dsimp only
    repeat' split
    all_goals simp [ih]; omega

theorem konigPrefix_arbExt {u : List (Fin 3)} (hu : ArbitrarilyExtendable u) (n : Nat) :
    ArbitrarilyExtendable (konigPrefix u n) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    unfold konigPrefix; dsimp only
    split
    · rename_i h0; exact h0
    · split
      · rename_i _ h1; exact h1
      · rename_i h0 h1
        rcases arbitrarilyExtendable_step ih with c0 | c1 | c2
        · exact False.elim (h0 c0)
        · exact False.elim (h1 c1)
        · exact c2

open Classical in
theorem konigPrefix_step (u : List (Fin 3)) (n k : Nat) (hk : k < u.length + n) :
    (konigPrefix u (n + 1))[k]'(by rw [konigPrefix_len]; omega) =
    (konigPrefix u n)[k]'(by rw [konigPrefix_len]; exact hk) := by
  have hk' : k < (konigPrefix u n).length := by rw [konigPrefix_len]; exact hk
  simp only [konigPrefix]
  split
  · exact List.getElem_append_left hk'
  · split
    · exact List.getElem_append_left hk'
    · exact List.getElem_append_left hk'

theorem konigPrefix_agree (u : List (Fin 3)) {m n k : Nat}
    (hkm : k < u.length + m) (hmn : m ≤ n) :
    (konigPrefix u n)[k]'(by rw [konigPrefix_len]; omega) =
    (konigPrefix u m)[k]'(by rw [konigPrefix_len]; exact hkm) := by
  revert hkm
  induction hmn with
  | refl => intro _; rfl
  | @step n' hle ih =>
    intro hkm
    have hle' : m ≤ n' := hle
    exact (konigPrefix_step u n' k (by omega)).trans (ih hkm)

/-- **König's Lemma for Ternary Square-Free Words (proved in full):**
    A finite word is infinitely extendable iff it is extendable to every finite depth. -/
theorem arbitrarilyExtendable_imp_infinitelyExtendable {u : List (Fin 3)}
    (hu : ArbitrarilyExtendable u) : InfinitelyExtendable u := by
  let w : Nat → Fin 3 := fun k =>
    (konigPrefix u (k + 1))[k]'(by rw [konigPrefix_len]; omega)
  have hPref : ∀ N k (hk : k < u.length + N),
      w k = (konigPrefix u N)[k]'(by rw [konigPrefix_len]; exact hk) := by
    intro N k hk
    by_cases hkn : k + 1 ≤ N
    · exact (konigPrefix_agree (m := k + 1) (n := N) (k := k) u (by omega) hkn).symm
    · exact konigPrefix_agree (m := N) (n := k + 1) (k := k) u hk (by omega)
  refine ⟨w, ?_, ?_⟩
  · intro i p hp
    have hsf : FinSquareFree (konigPrefix u (i + 2 * p)) :=
      konigPrefix_arbExt hu (i + 2 * p) 0
    rcases hsf i p hp (by rw [konigPrefix_len]; omega) with ⟨k, hk, hne⟩
    refine ⟨k, hk, ?_⟩
    rw [hPref (i + 2 * p) (i + k) (by omega), hPref (i + 2 * p) (i + p + k) (by omega)]
    exact hne
  · intro k hk
    simpa [konigPrefix] using hPref 0 k (by omega)

/-- Contrapositive: every dead end has a finite bound on its extension depth. -/
theorem not_infinitelyExtendable_imp_finite_depth {u : List (Fin 3)}
    (h : ¬ InfinitelyExtendable u) : ∃ d, ¬ ExtendableBy u d := by
  apply Classical.byContradiction
  intro hNo
  apply h
  apply arbitrarilyExtendable_imp_infinitelyExtendable
  intro d
  apply Classical.byContradiction
  intro hn
  exact hNo ⟨d, hn⟩


/-! ### 10. Shelton & Soni Paper II–III: Block Length Inequality (Proved in Full) -/

/-- A fixing block `FixesLetter u b p` induces `HasPeriodOn u (u.length + 1 - 2 * p) u.length p`. -/
theorem fixesLetter_hasPeriodOn_self {u : List (Fin 3)} {b : Fin 3} {p : Nat}
    (hfix : FixesLetter u b p) :
    HasPeriodOn u (u.length + 1 - 2 * p) u.length p := by
  have hp := hfix.2.1
  have hlen := hfix.2.2.1
  refine ⟨Nat.le_refl _, ?_⟩
  intro x hx hxr
  let j := x - (u.length + 1 - 2 * p)
  have hj : j < p - 1 := by omega
  have hper := fixesLetter_periodic_suffix hfix j hj
  have e1 : u.length + 1 - 2 * p + j = x := by omega
  have e2 : u.length + 1 - p + j = x + p := by omega
  simpa [e1, e2] using hper

/--
  **Block Length Inequality — Equal-Period Case (`I₁ = I₂`):**
  If two square-free words `u₁`, `u₂` agree on `[0, k)`, their extended words `u₁ ++ [b₁]`
  and `u₂ ++ [b₂]` disagree at position `k`, and both end in fixing blocks of the *same*
  period `p`, then it is impossible for both `u₁.length - k < p` and `u₂.length - k < p`.
-/
theorem block_length_inequality_eq
    {u₁ u₂ : List (Fin 3)} {b₁ b₂ : Fin 3} {k p : Nat}
    (hk₁ : k ≤ u₁.length) (hk₂ : k ≤ u₂.length)
    (hagree : ∀ j (hj : j < k), u₁[j]'(by omega) = u₂[j]'(by omega))
    (hdiff : (u₁ ++ [b₁])[k]'(by simp; omega) ≠ (u₂ ++ [b₂])[k]'(by simp; omega))
    (hfix₁ : FixesLetter u₁ b₁ p)
    (hfix₂ : FixesLetter u₂ b₂ p)
    (hd₁ : u₁.length - k < p)
    (hd₂ : u₂.length - k < p) : False := by
  rcases hfix₁ with ⟨_, hp, hlen₁, hsq₁⟩
  rcases hfix₂ with ⟨_, _, hlen₂, hsq₂⟩
  have hpk : p ≤ k := by omega
  let j₁ := k - (u₁.length + 1 - p)
  have hj₁ : j₁ < p := by omega
  have h1 := hsq₁ j₁ hj₁ (by omega)
  have e1L : u₁.length + 1 - 2 * p + j₁ = k - p := by omega
  have e1R : u₁.length + 1 - p + j₁ = k := by omega
  have hEq₁ : (u₁ ++ [b₁])[k - p]'(by simp; omega) = (u₁ ++ [b₁])[k]'(by simp; omega) := by
    simpa [e1L, e1R] using h1
  let j₂ := k - (u₂.length + 1 - p)
  have hj₂ : j₂ < p := by omega
  have h2 := hsq₂ j₂ hj₂ (by omega)
  have e2L : u₂.length + 1 - 2 * p + j₂ = k - p := by omega
  have e2R : u₂.length + 1 - p + j₂ = k := by omega
  have hEq₂ : (u₂ ++ [b₂])[k - p]'(by simp; omega) = (u₂ ++ [b₂])[k]'(by simp; omega) := by
    simpa [e2L, e2R] using h2
  have hlt_k : k - p < k := by omega
  have hL₁ : (u₁ ++ [b₁])[k - p]'(by simp; omega) = u₁[k - p]'(by omega) :=
    List.getElem_append_left (by omega)
  have hL₂ : (u₂ ++ [b₂])[k - p]'(by simp; omega) = u₂[k - p]'(by omega) :=
    List.getElem_append_left (by omega)
  have hSame : u₁[k - p]'(by omega) = u₂[k - p]'(by omega) := hagree (k - p) hlt_k
  apply hdiff
  rw [← hEq₁, ← hEq₂, hL₁, hL₂, hSame]

/--
  **Block Length Inequality — Strictly Ordered Case (`I₁ < I₂`):**
  Under the hypotheses of Shelton & Soni's Block Length Inequality (Paper II Theorem 1;
  Paper III, p. 49, eq. (1)), if `I₁ < I₂` and `d = min (I₁ - d₁) (I₂ - d₂) > 0`,
  then `I₂ - I₁ ≥ d`.
-/
theorem block_length_inequality_lt
    {u₁ u₂ : List (Fin 3)} {b₁ b₂ : Fin 3} {k I₁ I₂ : Nat}
    (hk₁ : k ≤ u₁.length) (hk₂ : k ≤ u₂.length)
    (hagree : ∀ j (hj : j < k), u₁[j]'(by omega) = u₂[j]'(by omega))
    (hfix₁ : FixesLetter u₁ b₁ I₁)
    (hfix₂ : FixesLetter u₂ b₂ I₂)
    (hlt : I₁ < I₂)
    (hd₁ : u₁.length - k < I₁)
    (hd₂ : u₂.length - k < I₂) :
    I₂ - I₁ ≥ min (I₁ - (u₁.length - k)) (I₂ - (u₂.length - k)) := by
  have hsf₁ : FinSquareFree u₁ := hfix₁.1
  have hI₁ : I₁ > 0 := hfix₁.2.1
  have hlen₁ : 2 * I₁ ≤ u₁.length + 1 := hfix₁.2.2.1
  have hlen₂ : 2 * I₂ ≤ u₂.length + 1 := hfix₂.2.2.1
  let L₁ := u₁.length + 1 - 2 * I₁
  let L₂ := u₂.length + 1 - 2 * I₂
  let r := I₂ - I₁
  have hr : r > 0 := by omega
  have hP_k : HasPeriodOn u₁ L₁ k I₁ :=
    hasPeriodOn_sub (fixesLetter_hasPeriodOn_self hfix₁) (Nat.le_refl _) hk₁
  have hQ_u2 : HasPeriodOn u₂ L₂ k I₂ :=
    hasPeriodOn_sub (fixesLetter_hasPeriodOn_self hfix₂) (Nat.le_refl _) hk₂
  -- Transfer period `I₂` from `u₂` to `u₁` on `[L₂, k)` using prefix agreement
  have hQ_u1 : HasPeriodOn u₁ L₂ k I₂ := by
    refine ⟨hk₁, ?_⟩
    intro x hx hxr
    have h1 : u₁[x]'(by omega) = u₂[x]'(by omega) := hagree x (by omega)
    have h2 : u₂[x]'(by omega) = u₂[x + I₂]'(by omega) := hpo_app (hpo_len hQ_u2) hQ_u2 x hx hxr
    have h3 : u₁[x + I₂]'(by omega) = u₂[x + I₂]'(by omega) := hagree (x + I₂) (by omega)
    rw [h1, h2, ← h3]
  by_cases hcase : L₂ + r ≤ L₁
  · -- Subcase A: `L₂ + r ≤ L₁`. Period `r = I₂ - I₁` holds on `[L₁ - r, k - I₁)`.
    have hPerR : HasPeriodOn u₁ (L₁ - r) (k - I₁) r := by
      refine ⟨by omega, ?_⟩
      intro x hx hxr
      have hxQ : x + I₂ < k := by omega
      have h1 : u₁[x]'(by omega) = u₁[x + I₂]'(by omega) :=
        hpo_app (hpo_len hQ_u1) hQ_u1 x (by omega) hxQ
      have h2 : u₁[x + r]'(by omega) = u₁[x + r + I₁]'(by omega) :=
        hpo_app (hpo_len hP_k) hP_k (x + r) (by omega) (by omega)
      have hEqIdx : u₁[x + r + I₁]'(by omega) = u₁[x + I₂]'(by omega) := by
        congr 1; omega
      rw [h1, h2, hEqIdx]
    have hBound : (k - I₁) - (L₁ - r) < 2 * r :=
      period_len_lt_two_mul hsf₁ hr hPerR
    omega
  · -- Subcase B: `L₁ < L₂ + r`. Period `r = I₂ - I₁` holds on `[L₂, k - I₁)`.
    have hPerR : HasPeriodOn u₁ L₂ (k - I₁) r := by
      refine ⟨by omega, ?_⟩
      intro x hx hxr
      have hxQ : x + I₂ < k := by omega
      have h1 : u₁[x]'(by omega) = u₁[x + I₂]'(by omega) :=
        hpo_app (hpo_len hQ_u1) hQ_u1 x hx hxQ
      have h2 : u₁[x + r]'(by omega) = u₁[x + r + I₁]'(by omega) :=
        hpo_app (hpo_len hP_k) hP_k (x + r) (by omega) (by omega)
      have hEqIdx : u₁[x + r + I₁]'(by omega) = u₁[x + I₂]'(by omega) := by
        congr 1; omega
      rw [h1, h2, hEqIdx]
    have hBound : (k - I₁) - L₂ < 2 * r :=
      period_len_lt_two_mul hsf₁ hr hPerR
    omega

/--
  **Shelton & Soni's Block Length Inequality (Paper II Theorem 1; Paper III, p. 49, eq. (1)):**
  Let `u₁`, `u₂` be finite ternary square-free words agreeing on `[0, k)` such that
  `u₁ ++ [b₁]` and `u₂ ++ [b₂]` disagree at position `k`, and `b₁`, `b₂` are `L`-fixed
  by fixing blocks of lengths `I₁`, `I₂`. Define `d₁ = u₁.length - k`, `d₂ = u₂.length - k`,
  and `d = min (I₁ - d₁) (I₂ - d₂)`. If `d > 0`, then `|I₁ - I₂| ≥ d`
  (stated in `Nat` as `I₁ + d ≤ I₂ ∨ I₂ + d ≤ I₁`).
-/
theorem block_length_inequality
    {u₁ u₂ : List (Fin 3)} {b₁ b₂ : Fin 3} {k I₁ I₂ : Nat}
    (hk₁ : k ≤ u₁.length) (hk₂ : k ≤ u₂.length)
    (hagree : ∀ j (hj : j < k), u₁[j]'(by omega) = u₂[j]'(by omega))
    (hdiff : (u₁ ++ [b₁])[k]'(by simp; omega) ≠ (u₂ ++ [b₂])[k]'(by simp; omega))
    (hfix₁ : FixesLetter u₁ b₁ I₁)
    (hfix₂ : FixesLetter u₂ b₂ I₂)
    (hd : min (I₁ - (u₁.length - k)) (I₂ - (u₂.length - k)) > 0) :
    let d := min (I₁ - (u₁.length - k)) (I₂ - (u₂.length - k))
    I₁ + d ≤ I₂ ∨ I₂ + d ≤ I₁ := by
  have hd₁ : u₁.length - k < I₁ := by omega
  have hd₂ : u₂.length - k < I₂ := by omega
  by_cases hlt : I₁ < I₂
  · left
    have h := block_length_inequality_lt hk₁ hk₂ hagree hfix₁ hfix₂ hlt hd₁ hd₂
    omega
  · by_cases hgt : I₂ < I₁
    · right
      have hagree' : ∀ j (hj : j < k), u₂[j]'(by omega) = u₁[j]'(by omega) :=
        fun j hj => (hagree j hj).symm
      have h := block_length_inequality_lt hk₂ hk₁ hagree' hfix₂ hfix₁ hgt hd₂ hd₁
      omega
    · exfalso
      have heq : I₁ = I₂ := by omega
      subst heq
      exact block_length_inequality_eq hk₁ hk₂ hagree hdiff hfix₁ hfix₂ hd₁ hd₂


end A085794
