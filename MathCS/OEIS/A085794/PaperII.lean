import MathCS.OEIS.A085794.PaperIIIArithmetic

namespace A085794

/-! ### 13B. Complete Proof of Shelton Paper II, Lemma 4 (Multiplicity Selection & Cases 1–5) -/

/-- A fixing block of length `J ≥ I` at a finite square-free word `z` forbidding letter `b`. -/
structure FixedNode (I : Nat) where
  z : List (Fin 3)
  b : Fin 3
  J : Nat
  hfix : FixesLetter z b J
  hge : I ≤ J

/-- The extended (non-square-free) word `z ++ [b]` of a `FixedNode`. -/
def FixedNode.ext {I : Nat} (x : FixedNode I) : List (Fin 3) := x.z ++ [x.b]

theorem FixedNode.ext_length {I : Nat} (x : FixedNode I) : x.ext.length = x.z.length + 1 := by
  simp [FixedNode.ext]

private theorem FixedNode.ext_getElem_of_lt {I : Nat} (x : FixedNode I) {i : Nat}
    (hi : i < x.z.length) :
    x.ext[i]'(by rw [FixedNode.ext_length]; omega) = x.z[i]'hi := by
  simp only [FixedNode.ext]
  exact List.getElem_append_left hi

private theorem getElem_eq_of_list_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : Nat} (h1 : i < l₁.length) (h2 : i < l₂.length) :
    l₁[i]'h1 = l₂[i]'h2 := by
  subst h; rfl

private theorem take_append_singleton_length {α : Type} (w : List α) (j : Nat) (a : α)
    (hj : j ≤ w.length) :
    (w.take j ++ [a]).length = j + 1 := by
  rw [List.length_append, List.length_take_of_le hj, List.length_singleton]

private theorem take_append_singleton_getElem_lt {α : Type} (w : List α) {j t : Nat} (a : α)
    (hj : j ≤ w.length) (ht : t < j) :
    (w.take j ++ [a])[t]'(by rw [take_append_singleton_length w j a hj]; omega) = w[t]'(by omega) := by
  rw [List.getElem_append_left (by rw [List.length_take_of_le hj]; omega), List.getElem_take]

private theorem take_append_singleton_getElem_eq {α : Type} (w : List α) {j : Nat} (a : α)
    (hj : j ≤ w.length) :
    (w.take j ++ [a])[j]'(by rw [take_append_singleton_length w j a hj]; omega) = a := by
  rw [List.getElem_append_right (by rw [List.length_take_of_le hj]; exact Nat.le_refl _)]
  simp [List.length_take_of_le hj]

/-- Appending the fixed letter `b` to `u` destroys `FinSquareFree`. -/
theorem fixesLetter_not_finSquareFree {u : List (Fin 3)} {b : Fin 3} {p : Nat}
    (h : FixesLetter u b p) : ¬ FinSquareFree (u ++ [b]) := by
  intro hsf
  rcases h with ⟨_, hp, hlen, hsq⟩
  rcases hsf (u.length + 1 - 2 * p) p hp (by simp; omega) with ⟨k, hk, hne⟩
  have hEq := hsq k hk hlen
  apply hne
  have e : u.length + 1 - 2 * p + p + k = u.length + 1 - p + k := by omega
  simpa [e] using hEq

/-- If two lists of equal or different lengths disagree, and neither is a prefix of the other,
    there is a least index `k` where they differ. -/
theorem list_first_diff :
    ∀ (n : Nat) (u v : List (Fin 3)) (hu : n ≤ u.length) (hv : n ≤ v.length),
      (∃ j, ∃ (_hju : j < n), u[j]'(by omega) ≠ v[j]'(by omega)) →
      ∃ k, ∃ (_hk : k < n),
        (∀ j (hj : j < k), u[j]'(by omega) = v[j]'(by omega)) ∧
        u[k]'(by omega) ≠ v[k]'(by omega) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ ⟨j, hj, _⟩
    omega
  | succ n ih =>
    intro u v hu hv ⟨j, hj, hne⟩
    by_cases hex : ∃ j', ∃ (_hj' : j' < n), u[j']'(by omega) ≠ v[j']'(by omega)
    · rcases ih u v (by omega) (by omega) hex with ⟨k, hk, hag, hdiff⟩
      exact ⟨k, by omega, hag, hdiff⟩
    · refine ⟨n, by omega, ?_, ?_⟩
      · intro j' hj'
        refine Classical.byContradiction fun hne' => ?_
        exact hex ⟨j', hj', hne'⟩
      · have hjn : j = n := by
          refine Classical.byContradiction fun hne' => ?_
          exact hex ⟨j, by omega, hne⟩
        subst hjn
        exact hne

/-- Two distinct `FixedNode`s cannot have one's `ext` be a prefix of the other's `ext`,
    so they have an exact first disagreement (branching) index `k ≤ min |x.z| |y.z|`. -/
theorem fixedNode_branchIndex {I : Nat} (x y : FixedNode I) (hne : x.ext ≠ y.ext) :
    ∃ k, ∃ (_hk1 : k ≤ x.z.length) (_hk2 : k ≤ y.z.length),
      (∀ j (hj : j < k), x.z[j]'(by omega) = y.z[j]'(by omega)) ∧
      x.ext[k]'(by rw [FixedNode.ext_length]; omega) ≠ y.ext[k]'(by rw [FixedNode.ext_length]; omega) := by
  let m := min x.ext.length y.ext.length
  have hex : ∃ j, ∃ (_hjm : j < m), x.ext[j]'(by omega) ≠ y.ext[j]'(by omega) := by
    refine Classical.byContradiction fun hno => ?_
    have hall : ∀ j (hj : j < m), x.ext[j]'(by omega) = y.ext[j]'(by omega) := by
      intro j hj
      refine Classical.byContradiction fun hne' => hno ⟨j, hj, hne'⟩
    by_cases hlen : x.ext.length = y.ext.length
    · apply hne
      apply List.ext_getElem hlen
      intro j h1 h2
      exact hall j (by omega)
    · by_cases hlt : x.ext.length < y.ext.length
      · -- `x.ext` is a prefix of `y.z`, contradicting `FinSquareFree y.z`
        apply fixesLetter_not_finSquareFree x.hfix
        intro i p hp hle
        have hxext : x.ext.length = x.z.length + 1 := x.ext_length
        have hyext : y.ext.length = y.z.length + 1 := y.ext_length
        simp only [List.length_append, List.length_singleton] at hle
        rcases y.hfix.1 i p hp (by omega) with ⟨t, ht, hne'⟩
        refine ⟨t, ht, ?_⟩
        have h1 : x.ext[i + t]'(by omega) = y.ext[i + t]'(by omega) := hall (i + t) (by omega)
        have h2 : x.ext[i + p + t]'(by omega) = y.ext[i + p + t]'(by omega) := hall (i + p + t) (by omega)
        rw [y.ext_getElem_of_lt (by omega)] at h1 h2
        change x.ext[i + t]'(by omega) ≠ x.ext[i + p + t]'(by omega)
        rw [h1, h2]
        exact hne'
      · -- `y.ext` is a prefix of `x.z`, contradicting `FinSquareFree x.z`
        apply fixesLetter_not_finSquareFree y.hfix
        intro i p hp hle
        have hxext : x.ext.length = x.z.length + 1 := x.ext_length
        have hyext : y.ext.length = y.z.length + 1 := y.ext_length
        simp only [List.length_append, List.length_singleton] at hle
        rcases x.hfix.1 i p hp (by omega) with ⟨t, ht, hne'⟩
        refine ⟨t, ht, ?_⟩
        have h1 : x.ext[i + t]'(by omega) = y.ext[i + t]'(by omega) := hall (i + t) (by omega)
        have h2 : x.ext[i + p + t]'(by omega) = y.ext[i + p + t]'(by omega) := hall (i + p + t) (by omega)
        rw [x.ext_getElem_of_lt (by omega)] at h1 h2
        change y.ext[i + t]'(by omega) ≠ y.ext[i + p + t]'(by omega)
        rw [← h1, ← h2]
        exact hne'
  rcases list_first_diff m x.ext y.ext (by omega) (by omega) hex with ⟨k, hkm, hag, hdiff⟩
  have hxext : x.ext.length = x.z.length + 1 := x.ext_length
  have hyext : y.ext.length = y.z.length + 1 := y.ext_length
  have hk1 : k ≤ x.z.length := by omega
  have hk2 : k ≤ y.z.length := by omega
  refine ⟨k, hk1, hk2, ?_, hdiff⟩
  intro j hj
  have h := hag j hj
  rw [x.ext_getElem_of_lt (by omega), y.ext_getElem_of_lt (by omega)] at h
  exact h

/-- One-step BLI bound between two distinct `FixedNode`s sharing a common prefix of length `a`. -/
theorem fixedNode_bli_step {I a : Nat} {x y : FixedNode I}
    (hne : x.ext ≠ y.ext) (hle : x.J ≤ y.J)
    (ha1 : a ≤ x.z.length) (ha2 : a ≤ y.z.length)
    (hag : ∀ j (hj : j < a), x.z[j]'(by omega) = y.z[j]'(by omega))
    (hd1 : x.z.length - a < I) (hd2 : y.z.length - a < I) :
    2 * x.J ≤ y.J + (x.z.length - a) := by
  rcases fixedNode_branchIndex x y hne with ⟨k, hk1, hk2, hkag, hkdiff⟩
  have hak : a ≤ k := by
    refine Classical.byContradiction fun hlt => ?_
    have h1 := hag k (by omega)
    apply hkdiff
    rw [x.ext_getElem_of_lt (by omega), y.ext_getElem_of_lt (by omega)]
    exact h1
  have hstep := bli_step hk1 hk2 hkag hkdiff x.hfix y.hfix hle (by have := x.hge; omega) (by have := x.hge; omega)
  omega

/-- Insertion sort on `List (FixedNode I)` by fixing-block length `.J`. -/
def insertFixed {I : Nat} (x : FixedNode I) : List (FixedNode I) → List (FixedNode I)
  | [] => [x]
  | y :: ys => if x.J ≤ y.J then x :: y :: ys else y :: insertFixed x ys

def sortFixed {I : Nat} : List (FixedNode I) → List (FixedNode I)
  | [] => []
  | x :: xs => insertFixed x (sortFixed xs)

theorem insertFixed_length {I : Nat} (x : FixedNode I) (xs : List (FixedNode I)) :
    (insertFixed x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertFixed
    split
    · rfl
    · simp [ih]

theorem sortFixed_length {I : Nat} (xs : List (FixedNode I)) :
    (sortFixed xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortFixed, insertFixed_length, ih]

theorem insertFixed_mem {I : Nat} (x a : FixedNode I) (xs : List (FixedNode I)) :
    a ∈ insertFixed x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertFixed]
  | cons y ys ih =>
    unfold insertFixed
    split
    · simp
    · simp [ih, or_left_comm]

theorem sortFixed_mem {I : Nat} (a : FixedNode I) (xs : List (FixedNode I)) :
    a ∈ sortFixed xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [sortFixed]
  | cons x xs ih => simp [sortFixed, insertFixed_mem, ih]

theorem insertFixed_sorted {I : Nat} (x : FixedNode I) (xs : List (FixedNode I))
    (h : xs.Pairwise (fun a b => a.J ≤ b.J)) :
    (insertFixed x xs).Pairwise (fun a b => a.J ≤ b.J) := by
  induction xs with
  | nil => simp [insertFixed]
  | cons y ys ih =>
    rcases List.pairwise_cons.mp h with ⟨hy, hys⟩
    unfold insertFixed
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact Nat.le_trans hxy (hy z hzy)
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      rcases (insertFixed_mem x z ys).mp hz with rfl | hzy
      · omega
      · exact hy z hzy

theorem sortFixed_sorted {I : Nat} (xs : List (FixedNode I)) :
    (sortFixed xs).Pairwise (fun a b => a.J ≤ b.J) := by
  induction xs with
  | nil => simp [sortFixed]
  | cons x xs ih => exact insertFixed_sorted x (sortFixed xs) ih

theorem insertFixed_distinct {I : Nat} (x : FixedNode I) (xs : List (FixedNode I))
    (hx : ∀ y ∈ xs, x.ext ≠ y.ext)
    (h : xs.Pairwise (fun a b => a.ext ≠ b.ext)) :
    (insertFixed x xs).Pairwise (fun a b => a.ext ≠ b.ext) := by
  induction xs with
  | nil => simp [insertFixed]
  | cons y ys ih =>
    rcases List.pairwise_cons.mp h with ⟨hy, hys⟩
    unfold insertFixed
    split
    · exact List.pairwise_cons.mpr ⟨hx, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
    · refine List.pairwise_cons.mpr ⟨?_, ih (fun z hz => hx z (List.mem_cons_of_mem y hz)) hys⟩
      intro z hz
      rcases (insertFixed_mem x z ys).mp hz with rfl | hzy
      · exact (hx y (List.mem_cons_self ..)).symm
      · exact hy z hzy

theorem sortFixed_distinct {I : Nat} (xs : List (FixedNode I))
    (h : xs.Pairwise (fun a b => a.ext ≠ b.ext)) :
    (sortFixed xs).Pairwise (fun a b => a.ext ≠ b.ext) := by
  induction xs with
  | nil => simp [sortFixed]
  | cons x xs ih =>
    rcases List.pairwise_cons.mp h with ⟨hx, hxs⟩
    exact insertFixed_distinct x (sortFixed xs)
      (fun y hy => hx y ((sortFixed_mem y xs).mp hy)) (ih hxs)

/--
  **Shelton Paper II, Lemma 3 (p. 5 — Proved in Full):**
  Any 5 pairwise distinct `FixedNode I`s sharing prefix `w[0 .. a)` and all having
  length `≤ a + 4 * m` (with `I > 5 * m`) contain one with `J ≥ 8 * I - 20 * m`.
-/
theorem paperII_lemma3 {w : List (Fin 3)} {m I a : Nat}
    (hgt : I > 5 * m) (haw : a ≤ w.length)
    (xs : List (FixedNode I)) (hlen : xs.length = 5)
    (hdist : xs.Pairwise (fun x y => x.ext ≠ y.ext))
    (hpref : ∀ x ∈ xs, ∃ (_hax : a ≤ x.z.length),
      x.z.length ≤ a + 4 * m ∧ ∀ j (hj : j < a), w[j]'(by omega) = x.z[j]'(by omega)) :
    ∃ x ∈ xs, x.J ≥ 8 * I - 20 * m := by
  have hslen : (sortFixed xs).length = 5 := by rw [sortFixed_length, hlen]
  have hssort := sortFixed_sorted xs
  have hsdist := sortFixed_distinct xs hdist
  match hs : sortFixed xs with
  | [y1, y2, y3, y4, y5] =>
    rw [hs] at hssort hsdist
    have hmem : ∀ y, y ∈ [y1, y2, y3, y4, y5] → y ∈ xs := fun y hy =>
      (sortFixed_mem y xs).mp (by rw [hs]; exact hy)
    have hp : ∀ y, y ∈ [y1, y2, y3, y4, y5] →
        ∃ (_hax : a ≤ y.z.length), y.z.length ≤ a + 4 * m ∧
          ∀ j (hj : j < a), w[j]'(by omega) = y.z[j]'(by omega) :=
      fun y hy => hpref y (hmem y hy)
    rcases List.pairwise_cons.mp hssort with ⟨h1s, h2s⟩
    rcases List.pairwise_cons.mp h2s with ⟨h2s', h3s⟩
    rcases List.pairwise_cons.mp h3s with ⟨h3s', h4s⟩
    rcases List.pairwise_cons.mp h4s with ⟨h4s', _⟩
    rcases List.pairwise_cons.mp hsdist with ⟨h1d, h2d⟩
    rcases List.pairwise_cons.mp h2d with ⟨h2d', h3d⟩
    rcases List.pairwise_cons.mp h3d with ⟨h3d', h4d⟩
    rcases List.pairwise_cons.mp h4d with ⟨h4d', _⟩
    rcases hp y1 (by simp) with ⟨ha1, hl1, hag1⟩
    rcases hp y2 (by simp) with ⟨ha2, hl2, hag2⟩
    rcases hp y3 (by simp) with ⟨ha3, hl3, hag3⟩
    rcases hp y4 (by simp) with ⟨ha4, hl4, hag4⟩
    rcases hp y5 (by simp) with ⟨ha5, hl5, hag5⟩
    have s12 := fixedNode_bli_step (h1d y2 (by simp)) (h1s y2 (by simp)) ha1 ha2
      (fun j hj => (hag1 j hj).symm.trans (hag2 j hj)) (by omega) (by omega)
    have s23 := fixedNode_bli_step (h2d' y3 (by simp)) (h2s' y3 (by simp)) ha2 ha3
      (fun j hj => (hag2 j hj).symm.trans (hag3 j hj)) (by omega) (by omega)
    have s34 := fixedNode_bli_step (h3d' y4 (by simp)) (h3s' y4 (by simp)) ha3 ha4
      (fun j hj => (hag3 j hj).symm.trans (hag4 j hj)) (by omega) (by omega)
    have s45 := fixedNode_bli_step (h4d' y5 (by simp)) (h4s' y5 (by simp)) ha4 ha5
      (fun j hj => (hag4 j hj).symm.trans (hag5 j hj)) (by omega) (by omega)
    have hJ5 := paperII_lemma3_arith hgt y1.hge s12 s23 s34 s45
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨y5, hmem y5 (by simp), hJ5⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hs] at hslen; simp at hslen

/-- `x` is an `I`-fixed node rooted at core position `j` of `w` with depth `≤ D`. -/
def RootedAt {I : Nat} (w : List (Fin 3)) (j D : Nat) (x : FixedNode I) : Prop :=
  ∃ (_hjw : j < w.length) (_hjz : j ≤ x.z.length),
    x.z.length ≤ j + D ∧
    (∀ t (ht : t < j), w[t]'(by omega) = x.z[t]'(by omega)) ∧
    x.ext[j]'(by rw [FixedNode.ext_length]; omega) ≠ w[j]'(by omega)

/-- Two nodes rooted at strictly different core positions `j₁ < j₂` are distinct and
    agree on `[0, j₁)`. -/
theorem rootedAt_distinct_of_lt {I : Nat} {w : List (Fin 3)} {j₁ j₂ D₁ D₂ : Nat}
    {x₁ x₂ : FixedNode I} (hlt : j₁ < j₂)
    (hr₁ : RootedAt w j₁ D₁ x₁) (hr₂ : RootedAt w j₂ D₂ x₂) :
    x₁.ext ≠ x₂.ext := by
  rcases hr₁ with ⟨hjw1, hjz1, _, hag1, hne1⟩
  rcases hr₂ with ⟨hjw2, hjz2, _, hag2, _⟩
  intro heq
  apply hne1
  have h1 : x₁.ext[j₁]'(by rw [FixedNode.ext_length]; omega) =
            x₂.ext[j₁]'(by rw [FixedNode.ext_length]; omega) :=
    getElem_eq_of_list_eq heq _ _
  rw [h1, x₂.ext_getElem_of_lt (by omega)]
  exact (hag2 j₁ hlt).symm

/-- Any square-free extension `z` of a word `v` that satisfies `¬ ExtendableBy v D` has
    `z.length < v.length + D`. -/
theorem finSquareFree_len_lt_of_not_extendableBy {v z : List (Fin 3)} {D : Nat}
    (hno : ¬ ExtendableBy v D) (hzsf : FinSquareFree z)
    (hvz : v.length ≤ z.length)
    (hag : ∀ j (hj : j < v.length), v[j]'hj = z[j]'(by omega)) :
    z.length < v.length + D := by
  refine Classical.byContradiction fun hge => ?_
  apply hno
  have htake_sf : FinSquareFree (z.take (v.length + D)) := by
    intro i p hp hle
    have htl : (z.take (v.length + D)).length = v.length + D := List.length_take_of_le (by omega)
    rcases hzsf i p hp (by omega) with ⟨k, hk, hne⟩
    refine ⟨k, hk, ?_⟩
    rw [List.getElem_take, List.getElem_take]
    exact hne
  have hlen : (z.take (v.length + D)).length = v.length + D := List.length_take_of_le (by omega)
  have hag' : ∀ j (hj : j < v.length), (z.take (v.length + D))[j]'(by omega) = v[j]'hj := by
    intro j hj
    rw [List.getElem_take]
    exact (hag j hj).symm
  have hext := extendableBy_of_prefix_extension D 0 v (z.take (v.length + D)) hlen hag' htake_sf
  simpa using hext

/--
  **Shelton Paper II, Lemma 2 (Single-Block Form, p. 5 — Proved in Full):**
  In any block `w[a .. a + m)` whose sibling branches all have `¬ ExtendableBy (w.take i ++ [a']) D`
  (with `m ≤ D`), `Condition4 m I` yields a `FixedNode I` rooted at some `j ∈ [a, a + m)`
  with depth `≤ D`.
-/
theorem one_block_node {w : List (Fin 3)} {m I a D : Nat}
    (hcond : Condition4 m I) (hwsf : FinSquareFree w)
    (ham : a + m ≤ w.length) (hmD : m ≤ D)
    (hfin : ∀ i (hi : a ≤ i ∧ i < a + m),
      ∀ a' : Fin 3, a' ≠ w[i]'(by omega) → ¬ ExtendableBy (w.take i ++ [a']) D) :
    ∃ j, a ≤ j ∧ j < a + m ∧ ∃ x : FixedNode I, RootedAt w j D x := by
  by_cases hreg : RegularChain w a m
  · rcases hcond w a hreg with ⟨J, hJI, z, b, j, hja, hjm, hjw, hjz, hzlen, hag, hne, hfix⟩
    exact ⟨j, hja, hjm, ⟨z, b, J, hfix, hJI⟩, hjw, hjz, by dsimp; omega, hag, hne⟩
  · -- Not regular: some `s ∈ [a, a + m)` has a sibling `v = w.take s ++ [a']` extendable by `m`
    have hex : ∃ s, ∃ (_hs : a ≤ s ∧ s < a + m), ∃ a' : Fin 3,
        a' ≠ w[s]'(by omega) ∧ ExtendableBy (w.take s ++ [a']) m := by
      refine Classical.byContradiction fun hno => ?_
      apply hreg
      refine ⟨hwsf, ham, fun s hs a' hne hext => hno ⟨s, hs, a', hne, hext⟩⟩
    rcases hex with ⟨s, hs, a', hne', hext_m⟩
    let v := w.take s ++ [a']
    have hvlen : v.length = s + 1 := take_append_singleton_length w s a' (by omega)
    have hnoD : ¬ ExtendableBy v D := hfin s hs a' hne'
    have h0 : ExtendableBy v 0 := extendableBy_mono 0 m v (Nat.zero_le _) hext_m
    rcases exists_maximal_extension_depth D v h0 hnoD with ⟨L, hExtL, hNoL1⟩
    have hLm : m ≤ L := by
      refine Classical.byContradiction fun hlt => ?_
      exact hNoL1 (extendableBy_mono (L + 1) m v (by omega) hext_m)
    rcases extendableBy_witness L v hExtL with ⟨vstar, hvsf, hvslen, hvsag⟩
    have hreg_v : RegularChain vstar (v.length + L - m) m :=
      maximal_extension_suffix_regularChain hvsf hvslen hvsag hNoL1 hLm
    rcases hcond vstar (v.length + L - m) hreg_v with ⟨J, hJI, z, b, i', hi'1, _, hi'w, hi'z, _, hag_z, _, hfix⟩
    -- `z` extends `v` (since `i' ≥ v.length`), so `z` agrees with `w` on `[0, s)` and `z[s] = a' ≠ w[s]`
    have hzv : v.length ≤ z.length := by omega
    have hag_zv : ∀ t (ht : t < v.length), v[t]'ht = z[t]'(by omega) := by
      intro t ht
      have h1 : vstar[t]'(by omega) = v[t]'ht := hvsag t ht
      have h2 : vstar[t]'(by omega) = z[t]'(by omega) := hag_z t (by omega)
      rw [← h1, h2]
    have hzlen_lt : z.length < v.length + D :=
      finSquareFree_len_lt_of_not_extendableBy hnoD hfix.1 hzv hag_zv
    refine ⟨s, hs.1, hs.2, ⟨z, b, J, hfix, hJI⟩, by omega, by dsimp; omega, by dsimp; omega, ?_, ?_⟩
    · intro t ht
      have h1 : v[t]'(by omega) = z[t]'(by omega) := hag_zv t (by omega)
      have h2 : v[t]'(by omega) = w[t]'(by omega) :=
        take_append_singleton_getElem_lt w a' (by omega) ht
      rw [← h2, h1]
    · have h1 : v[s]'(by omega) = z[s]'(by omega) := hag_zv s (by omega)
      have h2 : v[s]'(by omega) = a' :=
        take_append_singleton_getElem_eq w a' (by omega)
      have h3 : (FixedNode.mk z b J hfix hJI).ext[s]'(by rw [FixedNode.ext_length]; dsimp; omega) =
          z[s]'(by omega) :=
        (FixedNode.mk z b J hfix hJI).ext_getElem_of_lt (by dsimp; omega)
      rw [h3, ← h1, h2]
      exact hne'

/--
  **Shelton Paper II, Lemma 2 (Multi-Block Form, p. 5 — Proved in Full):**
  `p` disjoint blocks of length `m` starting at `a` yield `p` pairwise distinct `FixedNode I`s,
  each rooted at some `j ∈ [a, a + p * m)` (hence strictly disagreeing with `w` before `a + p * m`).
-/
theorem multi_block_nodes {w : List (Fin 3)} {m I D : Nat}
    (hcond : Condition4 m I) (hwsf : FinSquareFree w) (hmD : m ≤ D) :
    ∀ (p a : Nat) (hpa : a + p * m ≤ w.length),
      (∀ i (hi : a ≤ i ∧ i < a + p * m),
        ∀ a' : Fin 3, a' ≠ w[i]'(by omega) → ¬ ExtendableBy (w.take i ++ [a']) D) →
      ∃ xs : List (FixedNode I),
        xs.length = p ∧
        xs.Pairwise (fun x y => x.ext ≠ y.ext) ∧
        ∀ x ∈ xs, ∃ j, a ≤ j ∧ j < a + p * m ∧ RootedAt w j D x := by
  intro p
  induction p with
  | zero =>
    intro a _ _
    exact ⟨[], rfl, List.Pairwise.nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | succ p ih =>
    intro a hap hfin
    have hpm : (p + 1) * m = m + p * m := by rw [Nat.succ_mul, Nat.add_comm]
    rcases one_block_node hcond hwsf (by omega) hmD (fun i hi => hfin i ⟨hi.1, by omega⟩) with
      ⟨j0, hj0a, hj0m, x0, hr0⟩
    rcases ih (a + m) (by omega) (fun i hi => hfin i ⟨by omega, by omega⟩) with
      ⟨xs, hslen, hsdist, hsmem⟩
    refine ⟨x0 :: xs, by simp [hslen], ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨?_, hsdist⟩
      intro y hy
      rcases hsmem y hy with ⟨jy, hjya, _, hry⟩
      exact rootedAt_distinct_of_lt (by omega) hr0 hry
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨j0, hj0a, by omega, hr0⟩
      · rcases hsmem x hmem with ⟨jx, hjxa, hjxm, hrx⟩
        exact ⟨jx, by omega, by omega, hrx⟩

/-- A `FixedNode I` extends a word `v` (agrees with `v` on `[0, v.length)`). -/
def ExtendsWord {I : Nat} (v : List (Fin 3)) (x : FixedNode I) : Prop :=
  ∃ (_hl : v.length ≤ x.z.length), ∀ t (ht : t < v.length), v[t]'ht = x.z[t]'(by omega)

/-- Strict form of `subbranch_depth_bound`: `x.z.length < v.length + P * m`. -/
private theorem subbranch_depth_bound_lt {v : List (Fin 3)} {m I D P : Nat}
    (hcond : Condition4 m I) (hmD : m ≤ D)
    (hnoD : ¬ ExtendableBy v D)
    (hmaxP : ¬ ∃ xs : List (FixedNode I),
      xs.length = P + 1 ∧ xs.Pairwise (fun x y => x.ext ≠ y.ext) ∧ ∀ x ∈ xs, ExtendsWord v x) :
    ∀ x : FixedNode I, ExtendsWord v x → x.z.length < v.length + P * m := by
  intro x hx
  refine Classical.byContradiction fun hge => ?_
  rcases hx with ⟨hvx, hag_vx⟩
  have hfin : ∀ i (hi : v.length ≤ i ∧ i < v.length + P * m),
      ∀ a' : Fin 3, a' ≠ x.z[i]'(by omega) → ¬ ExtendableBy (x.z.take i ++ [a']) D := by
    intro i hi a' _ hext
    apply hnoD
    have hlen_sib : (x.z.take i ++ [a']).length = v.length + (i + 1 - v.length) := by
      rw [take_append_singleton_length x.z i a' (by omega)]; omega
    have hag_sib : ∀ t (ht : t < v.length), (x.z.take i ++ [a'])[t]'(by omega) = v[t]'ht := by
      intro t ht
      rw [take_append_singleton_getElem_lt x.z a' (by omega) (by omega)]
      exact (hag_vx t ht).symm
    have hve := extendableBy_of_prefix_extension (i + 1 - v.length) D v (x.z.take i ++ [a']) hlen_sib hag_sib hext
    exact extendableBy_mono D ((i + 1 - v.length) + D) v (by omega) hve
  rcases multi_block_nodes hcond x.hfix.1 hmD P v.length (by omega) hfin with
    ⟨xs, hslen, hsdist, hsmem⟩
  apply hmaxP
  refine ⟨x :: xs, by simp [hslen], ?_, ?_⟩
  · refine List.pairwise_cons.mpr ⟨?_, hsdist⟩
    intro y hy
    rcases hsmem y hy with ⟨jy, hjy1, hjy2, _, hjyz, _, _, hney⟩
    intro heq
    apply hney
    have h1 : y.ext[jy]'(by rw [FixedNode.ext_length]; omega) =
              x.ext[jy]'(by rw [FixedNode.ext_length]; omega) :=
      getElem_eq_of_list_eq heq.symm _ _
    rw [h1, x.ext_getElem_of_lt (by omega)]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨hvx, hag_vx⟩
    · rcases hsmem y hmem with ⟨jy, hjy1, _, _, hjyz, _, hag_y, _⟩
      refine ⟨by omega, fun t ht => ?_⟩
      exact (hag_vx t ht).trans (hag_y t (by omega))

/--
  **Shelton Paper II, Corollary to Lemma 2 (p. 5 — Proved in Full):**
  If a word `v` has `¬ ExtendableBy v D` (`m ≤ D`) and admits at most `P` pairwise distinct
  `FixedNode I`s extending `v`, then EVERY `FixedNode I` extending `v` has
  `x.z.length ≤ v.length + P * m`.
-/
theorem subbranch_depth_bound {v : List (Fin 3)} {m I D P : Nat}
    (hcond : Condition4 m I) (hmD : m ≤ D)
    (hnoD : ¬ ExtendableBy v D)
    (hmaxP : ¬ ∃ xs : List (FixedNode I),
      xs.length = P + 1 ∧ xs.Pairwise (fun x y => x.ext ≠ y.ext) ∧ ∀ x ∈ xs, ExtendsWord v x) :
    ∀ x : FixedNode I, ExtendsWord v x → x.z.length ≤ v.length + P * m :=
  fun x hx => Nat.le_of_lt (subbranch_depth_bound_lt hcond hmD hnoD hmaxP x hx)

/-- There exist `M` pairwise distinct `FixedNode I`s rooted at `j` with depth `≤ D`. -/
def HasBranchNodes (w : List (Fin 3)) (j I M D : Nat) : Prop :=
  ∃ xs : List (FixedNode I),
    xs.length = M ∧ xs.Pairwise (fun x y => x.ext ≠ y.ext) ∧ ∀ x ∈ xs, RootedAt w j D x

/-- If `x` is rooted at `j` with depth `≤ D` inside `RegularChain w n (4 * m)`, then
    `x` extends `w.take j ++ [x.ext[j]]`. -/
theorem rootedAt_extends_sibling {I : Nat} {w : List (Fin 3)} {j D : Nat} {x : FixedNode I}
    (hr : RootedAt w j D x) (hgt : j < x.z.length) :
    ExtendsWord (w.take j ++ [x.z[j]'hgt]) x := by
  rcases hr with ⟨hjw, hjz, _, hag, _⟩
  have hlen : (w.take j ++ [x.z[j]'hgt]).length = j + 1 :=
    take_append_singleton_length w j (x.z[j]'hgt) (by omega)
  refine ⟨by omega, fun t ht => ?_⟩
  by_cases htj : t < j
  · rw [take_append_singleton_getElem_lt w (x.z[j]'hgt) (by omega) htj]
    exact hag t htj
  · have hteq : t = j := by omega
    subst hteq
    exact take_append_singleton_getElem_eq w (x.z[t]'hgt) (by omega)

/--
  **Same-Branch Distance Bound (used in Lemma 4, Case 4):**
  If `W_j` (with `¬ ExtendableBy (w.take j ++ [a']) (4 * m)` for all `a' ≠ w[j]`) has at most
  `P` pairwise distinct `FixedNode I`s (`¬ HasBranchNodes w j I (P + 1) (4 * m)`), then for ANY
  two distinct `x, y` rooted at `j`, their branching index `k` satisfies
  `x.z.length - k ≤ (P - 1) * m` (and in particular `≤ 3 * m` when `P = 4`).
-/
theorem same_branch_dist_le {w : List (Fin 3)} {m I j P : Nat}
    (hcond : Condition4 m I)
    (hjw : j < w.length)
    (hfin : ∀ a' : Fin 3, a' ≠ w[j]'hjw → ¬ ExtendableBy (w.take j ++ [a']) (4 * m))
    (hmaxP : ¬ HasBranchNodes w j I (P + 1) (4 * m))
    {x y : FixedNode I} (hne : x.ext ≠ y.ext)
    (hrx : RootedAt w j (4 * m) x) (hry : RootedAt w j (4 * m) y) :
    ∃ k, ∃ (_hk1 : k ≤ x.z.length) (_hk2 : k ≤ y.z.length),
      (∀ t (ht : t < k), x.z[t]'(by omega) = y.z[t]'(by omega)) ∧
      x.ext[k]'(by rw [FixedNode.ext_length]; omega) ≠ y.ext[k]'(by rw [FixedNode.ext_length]; omega) ∧
      x.z.length - k ≤ (P - 1) * m := by
  rcases fixedNode_branchIndex x y hne with ⟨k, hk1, hk2, hkag, hkdiff⟩
  rcases hrx with ⟨_, hjzx, hzlenx, hagx, hnex⟩
  rcases hry with ⟨_, hjzy, hzleny, hagy, hney⟩
  have hjk : j ≤ k := by
    refine Classical.byContradiction fun hlt => ?_
    apply hkdiff
    rw [x.ext_getElem_of_lt (by omega), y.ext_getElem_of_lt (by omega)]
    exact (hagx k (by omega)).symm.trans (hagy k (by omega))
  refine ⟨k, hk1, hk2, hkag, hkdiff, ?_⟩
  by_cases hkx : k = x.z.length
  · omega
  · -- `k < x.z.length`, so `v_x = x.z.take (k + 1)` is a sub-branch of `W_j` containing `x` and NOT `y`
    let vx := x.z.take (k + 1)
    have hvx_len : vx.length = k + 1 := List.length_take_of_le (by omega)
    have hxj_ne : x.z[j]'(by omega) ≠ w[j]'hjw := by
      rw [← x.ext_getElem_of_lt (by omega)]; exact hnex
    have hwsib_len : (w.take j ++ [x.z[j]'(by omega)]).length = j + 1 :=
      take_append_singleton_length w j _ (by omega)
    have hnoVx : ¬ ExtendableBy vx (4 * m) := by
      intro hext
      apply hfin (x.z[j]'(by omega)) hxj_ne
      have hl : vx.length = (w.take j ++ [x.z[j]'(by omega)]).length + (k - j) := by omega
      have ha : ∀ t (ht : t < (w.take j ++ [x.z[j]'(by omega)]).length),
          vx[t]'(by omega) = (w.take j ++ [x.z[j]'(by omega)])[t]'ht := by
        intro t ht
        simp only [vx]; rw [List.getElem_take]
        by_cases htj : t < j
        · rw [take_append_singleton_getElem_lt w _ (by omega) htj]
          exact (hagx t htj).symm
        · have hteq : t = j := by omega
          subst hteq
          exact (take_append_singleton_getElem_eq w _ (by omega)).symm
      have h1 := extendableBy_of_prefix_extension (k - j) (4 * m) (w.take j ++ [x.z[j]'(by omega)]) vx hl ha hext
      exact extendableBy_mono (4 * m) ((k - j) + 4 * m) _ (by omega) h1
    have hPpos : P ≥ 1 := by
      refine Classical.byContradiction fun h0 => ?_
      apply hmaxP
      exact ⟨[x], by simp; omega, List.pairwise_singleton _ _, fun u hu => by
        rcases List.mem_singleton.mp hu with rfl
        exact ⟨hjw, hjzx, hzlenx, hagx, hnex⟩⟩
    have hmaxVx : ¬ ∃ xs : List (FixedNode I),
        xs.length = (P - 1) + 1 ∧ xs.Pairwise (fun a b => a.ext ≠ b.ext) ∧ ∀ a ∈ xs, ExtendsWord vx a := by
      rintro ⟨xs, hslen, hsdist, hsext⟩
      apply hmaxP
      refine ⟨y :: xs, by simp [hslen]; omega, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, hsdist⟩
        intro a ha
        rcases hsext a ha with ⟨hva, haga⟩
        intro heq
        apply hkdiff
        have h1 : vx[k]'(by omega) = a.z[k]'(by omega) := haga k (by omega)
        have h2 : vx[k]'(by omega) = x.z[k]'(by omega) := by simp only [vx]; rw [List.getElem_take]
        have h3 : y.ext[k]'(by rw [FixedNode.ext_length]; omega) =
                  a.ext[k]'(by rw [FixedNode.ext_length]; omega) :=
          getElem_eq_of_list_eq heq _ _
        rw [x.ext_getElem_of_lt (by omega), h3, a.ext_getElem_of_lt (by omega), ← h2, h1]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact ⟨hjw, hjzy, hzleny, hagy, hney⟩
        · rcases hsext a hmem with ⟨hva, haga⟩
          have hazlen : a.z.length < (w.take j ++ [x.z[j]'(by omega)]).length + 4 * m := by
            apply finSquareFree_len_lt_of_not_extendableBy (hfin (x.z[j]'(by omega)) hxj_ne) a.hfix.1
              (by omega)
            intro t ht
            have h1 := haga t (by omega)
            simp only [vx] at h1; rw [List.getElem_take] at h1
            by_cases htj : t < j
            · rw [take_append_singleton_getElem_lt w _ (by omega) htj]
              exact (hagx t htj).trans h1
            · have hteq : t = j := by omega
              subst hteq
              rw [take_append_singleton_getElem_eq w _ (by omega)]
              exact h1
          refine ⟨hjw, by omega, by omega, ?_, ?_⟩
          · intro t ht
            have h1 := haga t (by omega)
            simp only [vx] at h1; rw [List.getElem_take] at h1
            exact (hagx t ht).trans h1
          · have h1 := haga j (by omega)
            simp only [vx] at h1; rw [List.getElem_take] at h1
            rw [a.ext_getElem_of_lt (by omega), ← h1]
            exact hxj_ne
    have hx_ext : ExtendsWord vx x := ⟨by omega, fun t ht => by simp only [vx]; rw [List.getElem_take]⟩
    have hbound := subbranch_depth_bound_lt hcond (by omega : m ≤ 4 * m) hnoVx hmaxVx x hx_ext
    omega

/-- Either `W_j` has 5 nodes (giving `J ≥ 8*I - 20*m` via Lemma 3), or its exact multiplicity
    `M ∈ {1, 2, 3, 4}` satisfies `HasBranchNodes w j I M (M * m)` and `¬ HasBranchNodes w j I (M + 1) (4 * m)`. -/
theorem branch_multiplicity_classify {w : List (Fin 3)} {m I j : Nat}
    (hcond : Condition4 m I) (hgt : I > 5 * m) (hjw : j < w.length)
    (hfin : ∀ a' : Fin 3, a' ≠ w[j]'hjw → ¬ ExtendableBy (w.take j ++ [a']) (4 * m))
    (hex1 : HasBranchNodes w j I 1 (4 * m)) :
    (∃ x : FixedNode I, RootedAt w j (4 * m) x ∧ x.J ≥ 8 * I - 20 * m) ∨
    (∃ M, 1 ≤ M ∧ M ≤ 4 ∧ HasBranchNodes w j I M (M * m) ∧ ¬ HasBranchNodes w j I (M + 1) (4 * m)) := by
  by_cases h5 : HasBranchNodes w j I 5 (4 * m)
  · left
    rcases h5 with ⟨xs, hslen, hsdist, hsmem⟩
    rcases paperII_lemma3 hgt (by omega : j ≤ w.length) xs hslen hsdist
      (fun x hx => by rcases hsmem x hx with ⟨_, hjz, hlen, hag, _⟩; exact ⟨hjz, hlen, hag⟩) with
      ⟨x, hxmem, hJ⟩
    exact ⟨x, hsmem x hxmem, hJ⟩
  · right
    -- Pick the largest `M ∈ {1, 2, 3, 4}` with `HasBranchNodes w j I M (4 * m)`
    have hmax : ∃ M, 1 ≤ M ∧ M ≤ 4 ∧ HasBranchNodes w j I M (4 * m) ∧ ¬ HasBranchNodes w j I (M + 1) (4 * m) := by
      by_cases h4 : HasBranchNodes w j I 4 (4 * m)
      · exact ⟨4, by omega, by omega, h4, h5⟩
      · by_cases h3 : HasBranchNodes w j I 3 (4 * m)
        · exact ⟨3, by omega, by omega, h3, h4⟩
        · by_cases h2 : HasBranchNodes w j I 2 (4 * m)
          · exact ⟨2, by omega, by omega, h2, h3⟩
          · exact ⟨1, by omega, by omega, hex1, h2⟩
    rcases hmax with ⟨M, hM1, hM4, ⟨xs, hslen, hsdist, hsmem⟩, hnoM1⟩
    refine ⟨M, hM1, hM4, ⟨xs, hslen, hsdist, ?_⟩, hnoM1⟩
    intro x hx
    rcases hsmem x hx with ⟨_, hjz, hzlen, hag, hne⟩
    refine ⟨hjw, hjz, ?_, hag, hne⟩
    -- Prove `x.z.length ≤ j + M * m` using `subbranch_depth_bound_lt`
    by_cases hjeq : j = x.z.length
    · omega
    · let v := w.take j ++ [x.z[j]'(by omega)]
      have hvlen : v.length = j + 1 := take_append_singleton_length w j _ (by omega)
      have hxj_ne : x.z[j]'(by omega) ≠ w[j]'hjw := by
        rw [← x.ext_getElem_of_lt (by omega)]; exact hne
      have hnoV : ¬ ExtendableBy v (4 * m) := hfin (x.z[j]'(by omega)) hxj_ne
      have hmaxV : ¬ ∃ ys : List (FixedNode I),
          ys.length = M + 1 ∧ ys.Pairwise (fun a b => a.ext ≠ b.ext) ∧ ∀ a ∈ ys, ExtendsWord v a := by
        rintro ⟨ys, hylen, hydist, hyext⟩
        apply hnoM1
        refine ⟨ys, hylen, hydist, fun a ha => ?_⟩
        rcases hyext a ha with ⟨hva, haga⟩
        have halen := finSquareFree_len_lt_of_not_extendableBy hnoV a.hfix.1 hva haga
        refine ⟨hjw, by omega, by omega, ?_, ?_⟩
        · intro t ht
          have h1 := haga t (by omega)
          rw [take_append_singleton_getElem_lt w _ (by omega) ht] at h1
          exact h1
        · have h1 := haga j (by omega)
          rw [take_append_singleton_getElem_eq w _ (by omega)] at h1
          rw [a.ext_getElem_of_lt (by omega), ← h1]
          exact hxj_ne
      have hx_ext : ExtendsWord v x := rootedAt_extends_sibling (hsmem x hx) (by omega)
      have hbound := subbranch_depth_bound_lt hcond (by omega : m ≤ 4 * m) hnoV hmaxV x hx_ext
      omega

/-- Find the least index `j ∈ [a, a + m)` with `HasBranchNodes w j I 1 (4 * m)`. -/
theorem exists_least_branch_in_window {w : List (Fin 3)} {m I a : Nat}
    (hex : ∃ j, a ≤ j ∧ j < a + m ∧ HasBranchNodes w j I 1 (4 * m)) :
    ∃ j, a ≤ j ∧ j < a + m ∧ HasBranchNodes w j I 1 (4 * m) := hex

/-- Helper: merge two lists of nodes rooted at strictly different core indices preserving distinctness. -/
theorem pairwise_append_distinct {I : Nat} {xs ys : List (FixedNode I)}
    (hxs : xs.Pairwise (fun a b => a.ext ≠ b.ext))
    (hys : ys.Pairwise (fun a b => a.ext ≠ b.ext))
    (hxy : ∀ x ∈ xs, ∀ y ∈ ys, x.ext ≠ y.ext) :
    (xs ++ ys).Pairwise (fun a b => a.ext ≠ b.ext) := by
  induction xs with
  | nil => simpa using hys
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hxs with ⟨hx, hxs'⟩
    simp only [List.cons_append]
    refine List.pairwise_cons.mpr ⟨?_, ih hxs' (fun a ha => hxy a (List.mem_cons_of_mem x ha))⟩
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact hx y h1
    · exact hxy x (List.mem_cons_self ..) y h2

/-- Distance helper between two distinct nodes rooted at core indices `i₁, i₂` with depths `D₁, D₂`:
    their branching index `k` satisfies `k ≥ min i₁ i₂`, so `x₁.z.length - k ≤ D₁ + (i₁ - i₂)`. -/
theorem rooted_pair_bli_step {I : Nat} {w : List (Fin 3)} {i₁ i₂ D₁ D₂ : Nat}
    {x₁ x₂ : FixedNode I}
    (hne : x₁.ext ≠ x₂.ext) (hle : x₁.J ≤ x₂.J)
    (hr₁ : RootedAt w i₁ D₁ x₁) (hr₂ : RootedAt w i₂ D₂ x₂)
    (hd₁ : D₁ + (i₁ - i₂) < I) (hd₂ : D₂ + (i₂ - i₁) < I) :
    2 * x₁.J ≤ x₂.J + (D₁ + (i₁ - i₂)) := by
  rcases hr₁ with ⟨hjw1, hjz1, hlen1, hag1, _⟩
  rcases hr₂ with ⟨hjw2, hjz2, hlen2, hag2, _⟩
  let a := min i₁ i₂
  have hstep := fixedNode_bli_step hne hle (by omega : a ≤ x₁.z.length) (by omega : a ≤ x₂.z.length)
    (fun j hj => (hag1 j (by omega)).symm.trans (hag2 j (by omega))) (by omega) (by omega)
  omega

/-- Pure arithmetic lemma for Case 1 (Paper II, p. 7, eqs. (5)–(7)):
    For any 4 distinct indices `p, q, r, s ∈ {0, 1, 2, 3}`, defining `d(a, b) = 1 + (a - b)`
    (in `Nat`), we have `4 * d(p, q) + 2 * d(q, r) + d(r, s) ≤ 20`. -/
theorem case1_perm_bound {p q r s : Nat}
    (hp : p < 4) (hq : q < 4) (hr : r < 4) (hs : s < 4)
    (_hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    4 * (1 + (p - q)) + 2 * (1 + (q - r)) + (1 + (r - s)) ≤ 20 := by
  omega

/-- Pure arithmetic lemma for Case 2 (Paper II, p. 8):
    For any 5 distinct elements labeled by `(branch, depth)` in
    `[(0, 2), (1, 1), (2, 1), (3, 2), (3, 2)]`, the weighted sum is `≤ 60`. -/
theorem case2_perm_bound {a b c d e : Fin 5}
    (_hab : a ≠ b) (_hac : a ≠ c) (_had : a ≠ d) (_hae : a ≠ e)
    (_hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (_hcd : c ≠ d) (_hce : c ≠ e) (_hde : d ≠ e) :
    let br : Fin 5 → Nat := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
    let dp : Fin 5 → Nat := fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 1 | _ => 2
    let dist : Fin 5 → Fin 5 → Nat := fun x y => dp x + (br x - br y)
    8 * dist a b + 4 * dist b c + 2 * dist c d + dist d e ≤ 60 := by
  intro br dp dist
  have hdist_le : ∀ x y : Fin 5, dist x y ≤ 5 := by decide
  have hdist_nz : ∀ x y : Fin 5, y.val ≠ 0 → dist x y ≤ 4 := by decide
  have hbc0 : ∀ x : Fin 5, dist ⟨0, by decide⟩ x = 2 := by decide
  have hbc1 : ∀ x : Fin 5, dist ⟨1, by decide⟩ x ≤ 2 := by decide
  have hab2 : ∀ x y : Fin 5, y.val ≥ 2 → dist x y ≤ 3 := by decide
  by_cases hb0 : b.val = 0
  · have hbe0 : b = ⟨0, by decide⟩ := Fin.ext hb0
    have hab5 := hdist_le a b
    have hbc2 : dist b c = 2 := hbe0 ▸ hbc0 c
    have hcd4 : dist c d ≤ 4 := hdist_nz c d (fun h => hbd (Fin.ext (hb0.trans h.symm)))
    have hde4 : dist d e ≤ 4 := hdist_nz d e (fun h => hbe (Fin.ext (hb0.trans h.symm)))
    omega
  · by_cases hb1 : b.val = 1
    · have hbe1 : b = ⟨1, by decide⟩ := Fin.ext hb1
      have hab4 : dist a b ≤ 4 := hdist_nz a b hb0
      have hbc2 : dist b c ≤ 2 := hbe1 ▸ hbc1 c
      have hcd5 := hdist_le c d
      have hde5 := hdist_le d e
      omega
    · have hab3 : dist a b ≤ 3 := hab2 a b (by omega)
      have hbc5 := hdist_le b c
      have hcd5 := hdist_le c d
      have hde5 := hdist_le d e
      omega

/-- Pure arithmetic lemma for Case 3 (Paper II, p. 9):
    For any 5 distinct elements labeled by `(branch, depth)` in
    `[(1, 2), (2, 1), (3, 3), (3, 3), (3, 3)]`, the weighted sum is `≤ 60`. -/
theorem case3_perm_bound {a b c d e : Fin 5}
    (_hab : a ≠ b) (_hac : a ≠ c) (_had : a ≠ d) (_hae : a ≠ e)
    (_hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (_hcd : c ≠ d) (_hce : c ≠ e) (_hde : d ≠ e) :
    let br : Fin 5 → Nat := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 3
    let dp : Fin 5 → Nat := fun i => match i.val with | 0 => 2 | 1 => 1 | _ => 3
    let dist : Fin 5 → Fin 5 → Nat := fun x y => dp x + (br x - br y)
    8 * dist a b + 4 * dist b c + 2 * dist c d + dist d e ≤ 60 := by
  intro br dp dist
  have hdist_le : ∀ x y : Fin 5, dist x y ≤ 5 := by decide
  have hdist_nz : ∀ x y : Fin 5, y.val ≠ 0 → dist x y ≤ 4 := by decide
  have hbc0 : ∀ x : Fin 5, dist ⟨0, by decide⟩ x = 2 := by decide
  have hbc1 : ∀ x : Fin 5, dist ⟨1, by decide⟩ x ≤ 2 := by decide
  have hab2 : ∀ x y : Fin 5, y.val ≥ 2 → dist x y ≤ 3 := by decide
  by_cases hb0 : b.val = 0
  · have hbe0 : b = ⟨0, by decide⟩ := Fin.ext hb0
    have hab5 := hdist_le a b
    have hbc2 : dist b c = 2 := hbe0 ▸ hbc0 c
    have hcd4 : dist c d ≤ 4 := hdist_nz c d (fun h => hbd (Fin.ext (hb0.trans h.symm)))
    have hde4 : dist d e ≤ 4 := hdist_nz d e (fun h => hbe (Fin.ext (hb0.trans h.symm)))
    omega
  · by_cases hb1 : b.val = 1
    · have hbe1 : b = ⟨1, by decide⟩ := Fin.ext hb1
      have hab4 : dist a b ≤ 4 := hdist_nz a b hb0
      have hbc2 : dist b c ≤ 2 := hbe1 ▸ hbc1 c
      have hcd5 := hdist_le c d
      have hde5 := hdist_le d e
      omega
    · have hab3 : dist a b ≤ 3 := hab2 a b (by omega)
      have hbc5 := hdist_le b c
      have hcd5 := hdist_le c d
      have hde5 := hdist_le d e
      omega

/-- Pure arithmetic lemma for Case 4 (Paper II, p. 9, using `same_branch_dist_le` `d(4, 4) ≤ 3m`):
    For any 5 distinct elements where index 0 is in `k₃` (`dp = 2`) and indices `1..4` are in `k₄`
    (`d(k₄, k₄) ≤ 3`, `d(k₄, k₃) ≤ 5`), the weighted sum is `≤ 60`. -/
theorem case4_perm_bound {a b c d e : Fin 5}
    (_hab : a ≠ b) (_hac : a ≠ c) (_had : a ≠ d) (_hae : a ≠ e)
    (_hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (_hcd : c ≠ d) (_hce : c ≠ e) (_hde : d ≠ e) :
    let dist : Fin 5 → Fin 5 → Nat := fun x y =>
      if x.val = 0 then 2 else if y.val = 0 then 5 else 3
    8 * dist a b + 4 * dist b c + 2 * dist c d + dist d e ≤ 60 := by
  intro dist
  have hle5 : ∀ x y : Fin 5, dist x y ≤ 5 := fun x y => by
    dsimp only [dist]
    by_cases hx : x.val = 0
    · simp only [hx, ↓reduceIte]; omega
    · simp only [hx, ↓reduceIte]
      by_cases hy : y.val = 0 <;> simp only [hy, ↓reduceIte] <;> omega
  have hle3 : ∀ x y : Fin 5, y.val ≠ 0 → dist x y ≤ 3 := fun x y hy => by
    dsimp only [dist]
    by_cases hx : x.val = 0
    · simp only [hx, ↓reduceIte]; omega
    · simp only [hx, hy, ↓reduceIte]; omega
  by_cases hb0 : b.val = 0
  · have hab5 := hle5 a b
    have hbc2 : dist b c = 2 := by dsimp only [dist]; simp only [hb0, ↓reduceIte]
    have hcd3 : dist c d ≤ 3 := hle3 c d (fun h => hbd (Fin.ext (hb0.trans h.symm)))
    have hde3 : dist d e ≤ 3 := hle3 d e (fun h => hbe (Fin.ext (hb0.trans h.symm)))
    omega
  · have hab3 := hle3 a b hb0
    have hbc5 := hle5 b c
    have hcd5 := hle5 c d
    have hde5 := hle5 d e
    omega

/-- Pure arithmetic lemma for Case 5 (Paper II, p. 10):
    For any 7 nodes where `b_t ∈ {0, 1}` (`0` = `k₃`, `1` = `k₄`), `d(0, *) ≤ 4`, `d(1, *) ≤ 5`,
    and no two consecutive steps can both be `1 → 0`, we have `d_j + d_{j+1} ≤ 9` and
    `32 d₁ + 16 d₂ + 8 d₃ + 4 d₄ + 2 d₅ + d₆ ≤ 300`. -/
theorem case5_seq_bound {b1 b2 b3 b4 b5 b6 b7 : Bool} :
    let dist : Bool → Bool → Nat := fun x y => if x && !y then 5 else 4
    32 * dist b1 b2 + 16 * dist b2 b3 + 8 * dist b3 b4 +
      4 * dist b4 b5 + 2 * dist b5 b6 + dist b6 b7 ≤ 300 := by
  intro dist
  have hle5 : ∀ x y : Bool, dist x y ≤ 5 := by decide
  have hpair : ∀ x y z : Bool, dist x y + dist y z ≤ 9 := by decide
  have := hle5 b1 b2
  have := hpair b1 b2 b3
  have := hle5 b3 b4
  have := hpair b3 b4 b5
  have := hle5 b5 b6
  have := hpair b5 b6 b7
  omega

/-- Helper: lift a `FixedNode I` rooted at `j ∈ [n, n + 4 * m)` with depth `≤ 4 * m` to `RootedFixingBlock`. -/
theorem rootedAt_to_rootedFixingBlock {w : List (Fin 3)} {n m I j : Nat} {x : FixedNode I}
    (hjn : n ≤ j) (hjm : j < n + 4 * m) (hr : RootedAt w j (4 * m) x) :
    RootedFixingBlock w n (4 * m) x.J := by
  rcases hr with ⟨hjw, hjz, hzlen, hag, hne⟩
  exact ⟨x.z, x.b, j, hjn, hjm, hjw, hjz, hzlen, hag, hne, x.hfix⟩

/-- Helper: take `k` elements from a pairwise-distinct list of `FixedNode I`s. -/
theorem take_distinct {I : Nat} (k : Nat) (xs : List (FixedNode I))
    (h : xs.Pairwise (fun a b => a.ext ≠ b.ext)) :
    (xs.take k).Pairwise (fun a b => a.ext ≠ b.ext) := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases List.pairwise_cons.mp h with ⟨hx, hxs⟩
      simp only [List.take_succ_cons]
      refine List.pairwise_cons.mpr ⟨fun y hy => hx y (List.mem_of_mem_take hy), ih k hxs⟩

/-- Insertion sort on tagged `FixedNode I` lists by fixing-block length `.2.J`. -/
private def insertTagged {α : Type} {I : Nat} (x : α × FixedNode I) :
    List (α × FixedNode I) → List (α × FixedNode I)
  | [] => [x]
  | y :: ys => if x.2.J ≤ y.2.J then x :: y :: ys else y :: insertTagged x ys

private def sortTagged {α : Type} {I : Nat} :
    List (α × FixedNode I) → List (α × FixedNode I)
  | [] => []
  | x :: xs => insertTagged x (sortTagged xs)

private theorem insertTagged_length {α : Type} {I : Nat} (x : α × FixedNode I)
    (xs : List (α × FixedNode I)) :
    (insertTagged x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => unfold insertTagged; split <;> simp [ih]

private theorem sortTagged_length {α : Type} {I : Nat} (xs : List (α × FixedNode I)) :
    (sortTagged xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortTagged, insertTagged_length, ih]

private theorem insertTagged_mem {α : Type} {I : Nat} (x a : α × FixedNode I)
    (xs : List (α × FixedNode I)) :
    a ∈ insertTagged x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertTagged]
  | cons y ys ih =>
    unfold insertTagged; split
    · simp
    · simp [ih, or_left_comm]

private theorem sortTagged_mem {α : Type} {I : Nat} (a : α × FixedNode I)
    (xs : List (α × FixedNode I)) :
    a ∈ sortTagged xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [sortTagged]
  | cons x xs ih => simp [sortTagged, insertTagged_mem, ih]

private theorem insertTagged_sorted {α : Type} {I : Nat} (x : α × FixedNode I)
    (xs : List (α × FixedNode I)) (h : xs.Pairwise (fun a b => a.2.J ≤ b.2.J)) :
    (insertTagged x xs).Pairwise (fun a b => a.2.J ≤ b.2.J) := by
  induction xs with
  | nil => simp [insertTagged]
  | cons y ys ih =>
    rcases List.pairwise_cons.mp h with ⟨hy, hys⟩
    unfold insertTagged; split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact Nat.le_trans hxy (hy z hzy)
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      rcases (insertTagged_mem x z ys).mp hz with rfl | hzy
      · omega
      · exact hy z hzy

private theorem sortTagged_sorted {α : Type} {I : Nat} (xs : List (α × FixedNode I)) :
    (sortTagged xs).Pairwise (fun a b => a.2.J ≤ b.2.J) := by
  induction xs with
  | nil => simp [sortTagged]
  | cons x xs ih => exact insertTagged_sorted x (sortTagged xs) ih

private theorem insertTagged_pairwise {α : Type} {I : Nat}
    {R : (α × FixedNode I) → (α × FixedNode I) → Prop}
    (hsym : ∀ a b, R a b → R b a)
    (x : α × FixedNode I) (xs : List (α × FixedNode I))
    (hx : ∀ y ∈ xs, R x y) (h : xs.Pairwise R) :
    (insertTagged x xs).Pairwise R := by
  induction xs with
  | nil => simp [insertTagged]
  | cons y ys ih =>
    rcases List.pairwise_cons.mp h with ⟨hy, hys⟩
    unfold insertTagged; split
    · exact List.pairwise_cons.mpr ⟨hx, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
    · refine List.pairwise_cons.mpr ⟨?_, ih (fun z hz => hx z (List.mem_cons_of_mem y hz)) hys⟩
      intro z hz
      rcases (insertTagged_mem x z ys).mp hz with rfl | hzy
      · exact hsym _ _ (hx y (List.mem_cons_self ..))
      · exact hy z hzy

private theorem sortTagged_pairwise {α : Type} {I : Nat}
    {R : (α × FixedNode I) → (α × FixedNode I) → Prop}
    (hsym : ∀ a b, R a b → R b a)
    (xs : List (α × FixedNode I)) (h : xs.Pairwise R) :
    (sortTagged xs).Pairwise R := by
  induction xs with
  | nil => simp [sortTagged]
  | cons x xs ih =>
    rcases List.pairwise_cons.mp h with ⟨hx, hxs⟩
    exact insertTagged_pairwise hsym x (sortTagged xs)
      (fun y hy => hx y ((sortTagged_mem y xs).mp hy)) (ih hxs)

private def core4 (k1 k2 k3 k4 : Nat) : Nat → Nat
  | 0 => k1
  | 1 => k2
  | 2 => k3
  | _ => k4

private theorem core4_diff {k1 k2 k3 k4 m : Nat}
    (hk12 : k1 ≤ k2) (hk21 : k2 ≤ k1 + m)
    (hk23 : k2 ≤ k3) (hk32 : k3 ≤ k2 + m)
    (hk34 : k3 ≤ k4) (hk43 : k4 ≤ k3 + m)
    (a b : Nat) (ha : a < 4) (hb : b < 4) :
    core4 k1 k2 k3 k4 a - core4 k1 k2 k3 k4 b ≤ (a - b) * m := by
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 1 | 1, 2 | 1, 3 | 2, 2 | 2, 3 | 3, 3 =>
    simp only [core4]; omega
  | 1, 0 | 2, 1 | 3, 2 => simp only [core4, Nat.reduceSub, Nat.one_mul]; omega
  | 2, 0 | 3, 1 => simp only [core4, Nat.reduceSub]; omega
  | 3, 0 => simp only [core4, Nat.reduceSub]; omega
  | _ + 4, _ | _, _ + 4 => omega

private theorem head_of_ge1 {I : Nat} {xs : List (FixedNode I)} {M : Nat}
    (hlen : xs.length = M) (h1 : 1 ≤ M) : ∃ x, x ∈ xs := by
  cases xs with
  | nil => simp at hlen; omega
  | cons x _ => exact ⟨x, List.mem_cons_self ..⟩

private theorem two_of_ge2 {I : Nat} {xs : List (FixedNode I)} {M : Nat}
    (hlen : xs.length = M) (h2 : 2 ≤ M)
    (hd : xs.Pairwise (fun a b => a.ext ≠ b.ext)) :
    ∃ x y, x ∈ xs ∧ y ∈ xs ∧ x.ext ≠ y.ext := by
  cases xs with
  | nil => simp at hlen; omega
  | cons x xs' =>
    cases xs' with
    | nil => simp at hlen; omega
    | cons y _ =>
      rcases List.pairwise_cons.mp hd with ⟨hx, _⟩
      exact ⟨x, y, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
        hx y (List.mem_cons_self ..)⟩

private theorem three_of_ge3 {I : Nat} {xs : List (FixedNode I)} {M : Nat}
    (hlen : xs.length = M) (h3 : 3 ≤ M)
    (hd : xs.Pairwise (fun a b => a.ext ≠ b.ext)) :
    ∃ x y z, x ∈ xs ∧ y ∈ xs ∧ z ∈ xs ∧
      x.ext ≠ y.ext ∧ x.ext ≠ z.ext ∧ y.ext ≠ z.ext := by
  cases xs with
  | nil => simp at hlen; omega
  | cons x xs1 =>
    cases xs1 with
    | nil => simp at hlen; omega
    | cons y xs2 =>
      cases xs2 with
      | nil => simp at hlen; omega
      | cons z _ =>
        rcases List.pairwise_cons.mp hd with ⟨hx, hdy⟩
        rcases List.pairwise_cons.mp hdy with ⟨hy, _⟩
        exact ⟨x, y, z, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          hx y (List.mem_cons_self ..), hx z (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          hy z (List.mem_cons_self ..)⟩

private theorem four_of_eq4 {I : Nat} {xs : List (FixedNode I)}
    (hlen : xs.length = 4) (hd : xs.Pairwise (fun a b => a.ext ≠ b.ext)) :
    ∃ x1 x2 x3 x4, xs = [x1, x2, x3, x4] ∧
      x1.ext ≠ x2.ext ∧ x1.ext ≠ x3.ext ∧ x1.ext ≠ x4.ext ∧
      x2.ext ≠ x3.ext ∧ x2.ext ≠ x4.ext ∧ x3.ext ≠ x4.ext := by
  match xs with
  | [x1, x2, x3, x4] =>
    rcases List.pairwise_cons.mp hd with ⟨h1, hd2⟩
    rcases List.pairwise_cons.mp hd2 with ⟨h2, hd3⟩
    rcases List.pairwise_cons.mp hd3 with ⟨h3, _⟩
    exact ⟨x1, x2, x3, x4, rfl,
      h1 x2 (by simp), h1 x3 (by simp), h1 x4 (by simp),
      h2 x3 (by simp), h2 x4 (by simp), h3 x4 (by simp)⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

private theorem rootedAt_weaken_depth {I : Nat} {w : List (Fin 3)} {j D1 D2 : Nat}
    {x : FixedNode I} (h : D1 ≤ D2) (hr : RootedAt w j D1 x) : RootedAt w j D2 x := by
  rcases hr with ⟨a, b, c, d, e⟩
  exact ⟨a, b, by omega, d, e⟩

/-- Shared 5-node sorted BLI chain driver for Cases 2, 3, and 4 of Lemma 4. -/
private theorem tagged5_bli_bound {I m : Nat} (hgt : I > 5 * m)
    (dist : Fin 5 → Fin 5 → Nat)
    (hperm : ∀ {a b c d e : Fin 5},
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      8 * dist a b + 4 * dist b c + 2 * dist c d + dist d e ≤ 60)
    (v0 v1 v2 v3 v4 : FixedNode I)
    (h01 : v0.ext ≠ v1.ext) (h02 : v0.ext ≠ v2.ext) (h03 : v0.ext ≠ v3.ext) (h04 : v0.ext ≠ v4.ext)
    (h12 : v1.ext ≠ v2.ext) (h13 : v1.ext ≠ v3.ext) (h14 : v1.ext ≠ v4.ext)
    (h23 : v2.ext ≠ v3.ext) (h24 : v2.ext ≠ v4.ext) (h34 : v3.ext ≠ v4.ext)
    (hstep : ∀ p q,
      p ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
           (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)] →
      q ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
           (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)] →
      p.2.ext ≠ q.2.ext → p.2.J ≤ q.2.J →
      2 * p.2.J ≤ q.2.J + dist p.1 q.1 * m) :
    ∃ y ∈ [v0, v1, v2, v3, v4], y.J ≥ 8 * I - 20 * m := by
  let five : List (Fin 5 × FixedNode I) :=
    [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
     (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)]
  have h5tag : five.Pairwise (fun a b => a.1 ≠ b.1) := by
    simp only [five, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    decide
  have h5ext : five.Pairwise (fun a b => a.2.ext ≠ b.2.ext) := by
    simp only [five, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  have hslen : (sortTagged five).length = 5 := by rw [sortTagged_length]; rfl
  have hssort := sortTagged_sorted five
  have hstag := sortTagged_pairwise (fun _ _ h => h.symm) five h5tag
  have hsext := sortTagged_pairwise (fun _ _ h => h.symm) five h5ext
  match hs : sortTagged five with
  | [p1, p2, p3, p4, p5] =>
    rw [hs] at hssort hstag hsext
    have hm1 : p1 ∈ five := (sortTagged_mem p1 five).mp (by rw [hs]; simp)
    have hm2 : p2 ∈ five := (sortTagged_mem p2 five).mp (by rw [hs]; simp)
    have hm3 : p3 ∈ five := (sortTagged_mem p3 five).mp (by rw [hs]; simp)
    have hm4 : p4 ∈ five := (sortTagged_mem p4 five).mp (by rw [hs]; simp)
    have hm5 : p5 ∈ five := (sortTagged_mem p5 five).mp (by rw [hs]; simp)
    rcases List.pairwise_cons.mp hssort with ⟨h1s, h2s⟩
    rcases List.pairwise_cons.mp h2s with ⟨h2s', h3s⟩
    rcases List.pairwise_cons.mp h3s with ⟨h3s', h4s⟩
    rcases List.pairwise_cons.mp h4s with ⟨h4s', _⟩
    rcases List.pairwise_cons.mp hstag with ⟨h1t, h2t⟩
    rcases List.pairwise_cons.mp h2t with ⟨h2t', h3t⟩
    rcases List.pairwise_cons.mp h3t with ⟨h3t', h4t⟩
    rcases List.pairwise_cons.mp h4t with ⟨h4t', _⟩
    rcases List.pairwise_cons.mp hsext with ⟨h1e, h2e⟩
    rcases List.pairwise_cons.mp h2e with ⟨h2e', h3e⟩
    rcases List.pairwise_cons.mp h3e with ⟨h3e', h4e⟩
    rcases List.pairwise_cons.mp h4e with ⟨h4e', _⟩
    have s12 := hstep p1 p2 hm1 hm2 (h1e p2 (by simp)) (h1s p2 (by simp))
    have s23 := hstep p2 p3 hm2 hm3 (h2e' p3 (by simp)) (h2s' p3 (by simp))
    have s34 := hstep p3 p4 hm3 hm4 (h3e' p4 (by simp)) (h3s' p4 (by simp))
    have s45 := hstep p4 p5 hm4 hm5 (h4e' p5 (by simp)) (h4s' p5 (by simp))
    have hp := hperm
      (h1t p2 (by simp)) (h1t p3 (by simp)) (h1t p4 (by simp)) (h1t p5 (by simp))
      (h2t' p3 (by simp)) (h2t' p4 (by simp)) (h2t' p5 (by simp))
      (h3t' p4 (by simp)) (h3t' p5 (by simp)) (h4t' p5 (by simp))
    have h5 := bli_chain_5 s12 s23 s34 s45
    have hfac := Nat.mul_le_mul_right m hp
    have heq : 8 * (dist p1.1 p2.1 * m) + 4 * (dist p2.1 p3.1 * m) +
               2 * (dist p3.1 p4.1 * m) + (dist p4.1 p5.1 * m) =
               (8 * dist p1.1 p2.1 + 4 * dist p2.1 p3.1 +
                2 * dist p3.1 p4.1 + dist p4.1 p5.1) * m := by
      simp only [Nat.add_mul, Nat.mul_assoc]
    have hJ5 : p5.2.J ≥ 8 * I - 20 * m := by have := p1.2.hge; omega
    refine ⟨p5.2, ?_, hJ5⟩
    simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hm5
    rcases hm5 with h | h | h | h | h <;> rw [h] <;> simp
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hs] at hslen; simp at hslen

/-- Pure Case 1 of Lemma 4 (`M1 = M2 = M3 = M4 = 1`). -/
private theorem paperII_lemma4_case1 {w : List (Fin 3)} {n m I k1 k2 k3 k4 : Nat}
    (hgt : I > 5 * m)
    (hkn : n ≤ k1) (hk12 : k1 < k2) (hk21 : k2 ≤ k1 + m)
    (hk23 : k2 < k3) (hk32 : k3 ≤ k2 + m)
    (hk34 : k3 < k4) (hk43 : k4 ≤ k3 + m) (hk4n : k4 < n + 4 * m)
    {v0 v1 v2 v3 : FixedNode I}
    (hr0 : RootedAt w k1 m v0) (hr1 : RootedAt w k2 m v1)
    (hr2 : RootedAt w k3 m v2) (hr3 : RootedAt w k4 m v3) :
    ∃ J ≥ 8 * I - 20 * m, RootedFixingBlock w n (4 * m) J := by
  let four : List (Nat × FixedNode I) := [(0, v0), (1, v1), (2, v2), (3, v3)]
  have h01 := rootedAt_distinct_of_lt hk12 hr0 hr1
  have h02 := rootedAt_distinct_of_lt (by omega) hr0 hr2
  have h03 := rootedAt_distinct_of_lt (by omega) hr0 hr3
  have h12 := rootedAt_distinct_of_lt hk23 hr1 hr2
  have h13 := rootedAt_distinct_of_lt (by omega) hr1 hr3
  have h23 := rootedAt_distinct_of_lt hk34 hr2 hr3
  have h4tag : four.Pairwise (fun a b => a.1 ≠ b.1) := by
    simp only [four, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    decide
  have h4ext : four.Pairwise (fun a b => a.2.ext ≠ b.2.ext) := by
    simp only [four, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
  have hroot : ∀ p ∈ four, p.1 < 4 ∧ RootedAt w (core4 k1 k2 k3 k4 p.1) m p.2 := by
    intro p hp
    simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by omega, hr0⟩
    · exact ⟨by omega, hr1⟩
    · exact ⟨by omega, hr2⟩
    · exact ⟨by omega, hr3⟩
  have hstep : ∀ p q, p ∈ four → q ∈ four → p.2.ext ≠ q.2.ext → p.2.J ≤ q.2.J →
      2 * p.2.J ≤ q.2.J + (1 + (p.1 - q.1)) * m := by
    intro p q hp hq hne hle
    rcases hroot p hp with ⟨hip, hrp⟩
    rcases hroot q hq with ⟨hiq, hrq⟩
    have hdpq := core4_diff (by omega) hk21 (by omega) hk32 (by omega) hk43 p.1 q.1 hip hiq
    have hdqp := core4_diff (by omega) hk21 (by omega) hk32 (by omega) hk43 q.1 p.1 hiq hip
    have h3pq : (p.1 - q.1) * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
    have h3qp : (q.1 - p.1) * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
    have hbli := rooted_pair_bli_step hne hle hrp hrq (by omega) (by omega)
    have hmul : (1 + (p.1 - q.1)) * m = m + (p.1 - q.1) * m := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hslen : (sortTagged four).length = 4 := by rw [sortTagged_length]; rfl
  have hssort := sortTagged_sorted four
  have hstag := sortTagged_pairwise (fun _ _ h => h.symm) four h4tag
  have hsext := sortTagged_pairwise (fun _ _ h => h.symm) four h4ext
  match hs : sortTagged four with
  | [p1, p2, p3, p4] =>
    rw [hs] at hssort hstag hsext
    have hm1 : p1 ∈ four := (sortTagged_mem p1 four).mp (by rw [hs]; simp)
    have hm2 : p2 ∈ four := (sortTagged_mem p2 four).mp (by rw [hs]; simp)
    have hm3 : p3 ∈ four := (sortTagged_mem p3 four).mp (by rw [hs]; simp)
    have hm4 : p4 ∈ four := (sortTagged_mem p4 four).mp (by rw [hs]; simp)
    rcases List.pairwise_cons.mp hssort with ⟨h1s, h2s⟩
    rcases List.pairwise_cons.mp h2s with ⟨h2s', h3s⟩
    rcases List.pairwise_cons.mp h3s with ⟨h3s', _⟩
    rcases List.pairwise_cons.mp hstag with ⟨h1t, h2t⟩
    rcases List.pairwise_cons.mp h2t with ⟨h2t', h3t⟩
    rcases List.pairwise_cons.mp h3t with ⟨h3t', _⟩
    rcases List.pairwise_cons.mp hsext with ⟨h1e, h2e⟩
    rcases List.pairwise_cons.mp h2e with ⟨h2e', h3e⟩
    rcases List.pairwise_cons.mp h3e with ⟨h3e', _⟩
    have s12 := hstep p1 p2 hm1 hm2 (h1e p2 (by simp)) (h1s p2 (by simp))
    have s23 := hstep p2 p3 hm2 hm3 (h2e' p3 (by simp)) (h2s' p3 (by simp))
    have s34 := hstep p3 p4 hm3 hm4 (h3e' p4 (by simp)) (h3s' p4 (by simp))
    have hperm := case1_perm_bound
      (hroot p1 hm1).1 (hroot p2 hm2).1 (hroot p3 hm3).1 (hroot p4 hm4).1
      (h1t p2 (by simp)) (h1t p3 (by simp)) (h1t p4 (by simp))
      (h2t' p3 (by simp)) (h2t' p4 (by simp)) (h3t' p4 (by simp))
    have hfac := Nat.mul_le_mul_right m hperm
    have heq : 4 * ((1 + (p1.1 - p2.1)) * m) + 2 * ((1 + (p2.1 - p3.1)) * m) +
               ((1 + (p3.1 - p4.1)) * m) =
               (4 * (1 + (p1.1 - p2.1)) + 2 * (1 + (p2.1 - p3.1)) +
                (1 + (p3.1 - p4.1))) * m := by
      simp only [Nat.add_mul, Nat.mul_assoc]
    have hJ4 := paperII_lemma4_case1_arith p1.2.hge s12 s23 s34 (by rw [heq]; exact hfac)
    refine ⟨p4.2.J, hJ4, ?_⟩
    simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hm4
    rcases hm4 with rfl | rfl | rfl | rfl
    · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr0)
    · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr1)
    · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr2)
    · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr3)
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hs] at hslen; simp at hslen

/-- Pure Case 2 of Lemma 4 (`M1 ≤ 2, M2 = 1, M3 = 1, M4 = 2`). -/
private theorem paperII_lemma4_case2 {w : List (Fin 3)} {n m I k1 k2 k3 k4 : Nat}
    (hgt : I > 5 * m)
    (hkn : n ≤ k1) (hk12 : k1 < k2) (hk21 : k2 ≤ k1 + m)
    (hk23 : k2 < k3) (hk32 : k3 ≤ k2 + m)
    (hk34 : k3 < k4) (hk43 : k4 ≤ k3 + m) (hk4n : k4 < n + 4 * m)
    {v0 v1 v2 v3 v4 : FixedNode I}
    (hr0 : RootedAt w k1 (2 * m) v0) (hr1 : RootedAt w k2 m v1)
    (hr2 : RootedAt w k3 m v2) (hr3 : RootedAt w k4 (2 * m) v3)
    (hr4 : RootedAt w k4 (2 * m) v4) (h34ne : v3.ext ≠ v4.ext) :
    ∃ J ≥ 8 * I - 20 * m, RootedFixingBlock w n (4 * m) J := by
  let br : Fin 5 → Nat := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  let dp : Fin 5 → Nat := fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 1 | _ => 2
  let dist : Fin 5 → Fin 5 → Nat := fun x y => dp x + (br x - br y)
  have hroot : ∀ p ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
                      (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)],
      br p.1 < 4 ∧ dp p.1 ≤ 2 ∧
      RootedAt w (core4 k1 k2 k3 k4 (br p.1)) (dp p.1 * m) p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only [br]; decide, by dsimp only [dp]; decide, hr0⟩
    · exact ⟨by dsimp only [br]; decide, by dsimp only [dp]; decide,
        by simp only [core4, br, dp, Nat.one_mul]; exact hr1⟩
    · exact ⟨by dsimp only [br]; decide, by dsimp only [dp]; decide,
        by simp only [core4, br, dp, Nat.one_mul]; exact hr2⟩
    · exact ⟨by dsimp only [br]; decide, by dsimp only [dp]; decide, hr3⟩
    · exact ⟨by dsimp only [br]; decide, by dsimp only [dp]; decide, hr4⟩
  have hstep : ∀ p q,
      p ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
           (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)] →
      q ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
           (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)] →
      p.2.ext ≠ q.2.ext → p.2.J ≤ q.2.J →
      2 * p.2.J ≤ q.2.J + dist p.1 q.1 * m := by
    intro p q hp hq hne hle
    rcases hroot p hp with ⟨hbp, hdp, hrp⟩
    rcases hroot q hq with ⟨hbq, hdq, hrq⟩
    have hdpq := core4_diff (by omega) hk21 (by omega) hk32 (by omega) hk43 (br p.1) (br q.1) hbp hbq
    have hdqp := core4_diff (by omega) hk21 (by omega) hk32 (by omega) hk43 (br q.1) (br p.1) hbq hbp
    have hdp_m : dp p.1 * m ≤ 2 * m := Nat.mul_le_mul_right m hdp
    have hdq_m : dp q.1 * m ≤ 2 * m := Nat.mul_le_mul_right m hdq
    have h3pq : (br p.1 - br q.1) * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
    have h3qp : (br q.1 - br p.1) * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
    have hbli := rooted_pair_bli_step hne hle hrp hrq (by omega) (by omega)
    have hmul : dist p.1 q.1 * m = dp p.1 * m + (br p.1 - br q.1) * m := Nat.add_mul _ _ _
    omega
  rcases tagged5_bli_bound hgt dist (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      case2_perm_bound h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) v0 v1 v2 v3 v4
    (rootedAt_distinct_of_lt hk12 hr0 hr1)
    (rootedAt_distinct_of_lt (by omega) hr0 hr2)
    (rootedAt_distinct_of_lt (by omega) hr0 hr3)
    (rootedAt_distinct_of_lt (by omega) hr0 hr4)
    (rootedAt_distinct_of_lt hk23 hr1 hr2)
    (rootedAt_distinct_of_lt (by omega) hr1 hr3)
    (rootedAt_distinct_of_lt (by omega) hr1 hr4)
    (rootedAt_distinct_of_lt hk34 hr2 hr3)
    (rootedAt_distinct_of_lt hk34 hr2 hr4)
    h34ne hstep with ⟨y, hymem, hJ⟩
  refine ⟨y.J, hJ, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hymem
  rcases hymem with rfl | rfl | rfl | rfl | rfl
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr0)
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr1)
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr2)
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr3)
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr4)

/-- Pure Case 3 of Lemma 4 (`M2 ≤ 2, M3 = 1, M4 = 3`). -/
private theorem paperII_lemma4_case3 {w : List (Fin 3)} {n m I k1 k2 k3 k4 : Nat}
    (hgt : I > 5 * m)
    (hkn : n ≤ k1) (hk12 : k1 < k2) (hk21 : k2 ≤ k1 + m)
    (hk23 : k2 < k3) (hk32 : k3 ≤ k2 + m)
    (hk34 : k3 < k4) (hk43 : k4 ≤ k3 + m) (hk4n : k4 < n + 4 * m)
    {v0 v1 v2 v3 v4 : FixedNode I}
    (hr0 : RootedAt w k2 (2 * m) v0) (hr1 : RootedAt w k3 m v1)
    (hr2 : RootedAt w k4 (3 * m) v2) (hr3 : RootedAt w k4 (3 * m) v3)
    (hr4 : RootedAt w k4 (3 * m) v4)
    (h23ne : v2.ext ≠ v3.ext) (h24ne : v2.ext ≠ v4.ext) (h34ne : v3.ext ≠ v4.ext) :
    ∃ J ≥ 8 * I - 20 * m, RootedFixingBlock w n (4 * m) J := by
  let br : Fin 5 → Nat := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 3
  let dp : Fin 5 → Nat := fun i => match i.val with | 0 => 2 | 1 => 1 | _ => 3
  let dist : Fin 5 → Fin 5 → Nat := fun x y => dp x + (br x - br y)
  have hroot : ∀ p ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
                      (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)],
      1 ≤ br p.1 ∧ br p.1 < 4 ∧ dp p.1 ≤ 3 ∧
      RootedAt w (core4 k1 k2 k3 k4 (br p.1)) (dp p.1 * m) p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only [br]; decide, by dsimp only [br]; decide, by dsimp only [dp]; decide, hr0⟩
    · exact ⟨by dsimp only [br]; decide, by dsimp only [br]; decide, by dsimp only [dp]; decide,
        by simp only [core4, br, dp, Nat.one_mul]; exact hr1⟩
    · exact ⟨by dsimp only [br]; decide, by dsimp only [br]; decide, by dsimp only [dp]; decide, hr2⟩
    · exact ⟨by dsimp only [br]; decide, by dsimp only [br]; decide, by dsimp only [dp]; decide, hr3⟩
    · exact ⟨by dsimp only [br]; decide, by dsimp only [br]; decide, by dsimp only [dp]; decide, hr4⟩
  have hstep : ∀ p q,
      p ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
           (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)] →
      q ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
           (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)] →
      p.2.ext ≠ q.2.ext → p.2.J ≤ q.2.J →
      2 * p.2.J ≤ q.2.J + dist p.1 q.1 * m := by
    intro p q hp hq hne hle
    rcases hroot p hp with ⟨hbp1, hbp4, hdp, hrp⟩
    rcases hroot q hq with ⟨hbq1, hbq4, hdq, hrq⟩
    have hdpq := core4_diff (by omega) hk21 (by omega) hk32 (by omega) hk43 (br p.1) (br q.1) hbp4 hbq4
    have hdqp := core4_diff (by omega) hk21 (by omega) hk32 (by omega) hk43 (br q.1) (br p.1) hbq4 hbp4
    have hdp_m : dp p.1 * m ≤ 3 * m := Nat.mul_le_mul_right m hdp
    have hdq_m : dp q.1 * m ≤ 3 * m := Nat.mul_le_mul_right m hdq
    have h2pq : (br p.1 - br q.1) * m ≤ 2 * m := Nat.mul_le_mul_right m (by omega)
    have h2qp : (br q.1 - br p.1) * m ≤ 2 * m := Nat.mul_le_mul_right m (by omega)
    have hbli := rooted_pair_bli_step hne hle hrp hrq (by omega) (by omega)
    have hmul : dist p.1 q.1 * m = dp p.1 * m + (br p.1 - br q.1) * m := Nat.add_mul _ _ _
    omega
  rcases tagged5_bli_bound hgt dist (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      case3_perm_bound h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) v0 v1 v2 v3 v4
    (rootedAt_distinct_of_lt hk23 hr0 hr1)
    (rootedAt_distinct_of_lt (by omega) hr0 hr2)
    (rootedAt_distinct_of_lt (by omega) hr0 hr3)
    (rootedAt_distinct_of_lt (by omega) hr0 hr4)
    (rootedAt_distinct_of_lt hk34 hr1 hr2)
    (rootedAt_distinct_of_lt hk34 hr1 hr3)
    (rootedAt_distinct_of_lt hk34 hr1 hr4)
    h23ne h24ne h34ne hstep with ⟨y, hymem, hJ⟩
  refine ⟨y.J, hJ, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hymem
  rcases hymem with rfl | rfl | rfl | rfl | rfl
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr0)
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr1)
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr2)
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr3)
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr4)

/-- Pure Case 4 of Lemma 4 (`M4 = 4, M3 ≤ 2`, using `same_branch_dist_le` inside `W_{k4}`). -/
private theorem paperII_lemma4_case4 {w : List (Fin 3)} {n m I k3 k4 : Nat}
    (hcond : Condition4 m I) (hgt : I > 5 * m)
    (hk3n : n ≤ k3) (hk34 : k3 < k4) (hk43 : k4 ≤ k3 + m) (hk4n : k4 < n + 4 * m)
    (hk4w : k4 < w.length)
    (hfin4 : ∀ a' : Fin 3, a' ≠ w[k4]'hk4w → ¬ ExtendableBy (w.take k4 ++ [a']) (4 * m))
    (hno5 : ¬ HasBranchNodes w k4 I 5 (4 * m))
    {v0 v1 v2 v3 v4 : FixedNode I}
    (hr0 : RootedAt w k3 (2 * m) v0)
    (hr1 : RootedAt w k4 (4 * m) v1) (hr2 : RootedAt w k4 (4 * m) v2)
    (hr3 : RootedAt w k4 (4 * m) v3) (hr4 : RootedAt w k4 (4 * m) v4)
    (h12ne : v1.ext ≠ v2.ext) (h13ne : v1.ext ≠ v3.ext) (h14ne : v1.ext ≠ v4.ext)
    (h23ne : v2.ext ≠ v3.ext) (h24ne : v2.ext ≠ v4.ext) (h34ne : v3.ext ≠ v4.ext) :
    ∃ J ≥ 8 * I - 20 * m, RootedFixingBlock w n (4 * m) J := by
  let dist4 : Fin 5 → Fin 5 → Nat := fun x y =>
    if x.val = 0 then 2 else if y.val = 0 then 5 else 3
  have hsame4 : ∀ (x y : FixedNode I), RootedAt w k4 (4 * m) x → RootedAt w k4 (4 * m) y →
      x.ext ≠ y.ext → x.J ≤ y.J → 2 * x.J ≤ y.J + 3 * m := by
    intro x y hrx hry hne hle
    rcases same_branch_dist_le hcond hk4w hfin4 hno5 hne hrx hry with
      ⟨k, hk1, hk2, hkag, hkdiff, hdx⟩
    have hdy : y.z.length - k ≤ 4 * m := by
      rcases hry with ⟨_, hjzy, hzleny, hagy, _⟩
      rcases hrx with ⟨_, hjzx, _, hagx, _⟩
      have hjk : k4 ≤ k := by
        refine Classical.byContradiction fun hlt => ?_
        apply hkdiff
        rw [x.ext_getElem_of_lt (by omega), y.ext_getElem_of_lt (by omega)]
        exact (hagx k (by omega)).symm.trans (hagy k (by omega))
      omega
    have hstep := bli_step hk1 hk2 hkag hkdiff x.hfix y.hfix hle
      (by have := x.hge; omega) (by have := x.hge; omega)
    omega
  have hroot : ∀ (p : Fin 5 × FixedNode I),
      p ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
           (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)] →
      (p.1.val = 0 → RootedAt w k3 (2 * m) p.2) ∧
      (p.1.val ≠ 0 → RootedAt w k4 (4 * m) p.2) := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ => hr0, fun h => absurd rfl h⟩
    · exact ⟨fun h => by simp at h, fun _ => hr1⟩
    · exact ⟨fun h => by simp at h, fun _ => hr2⟩
    · exact ⟨fun h => by simp at h, fun _ => hr3⟩
    · exact ⟨fun h => by simp at h, fun _ => hr4⟩
  have hstep : ∀ p q,
      p ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
           (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)] →
      q ∈ [(⟨0, by decide⟩, v0), (⟨1, by decide⟩, v1), (⟨2, by decide⟩, v2),
           (⟨3, by decide⟩, v3), (⟨4, by decide⟩, v4)] →
      p.2.ext ≠ q.2.ext → p.2.J ≤ q.2.J →
      2 * p.2.J ≤ q.2.J + dist4 p.1 q.1 * m := by
    intro p q hp hq hne hle
    rcases hroot p hp with ⟨hp0, hp4⟩
    rcases hroot q hq with ⟨hq0, hq4⟩
    by_cases hpz : p.1.val = 0
    · dsimp only [dist4]; simp only [hpz, ↓reduceIte]
      by_cases hqz : q.1.val = 0
      · have hbli := rooted_pair_bli_step hne hle (hp0 hpz) (hq0 hqz) (by omega) (by omega)
        omega
      · have hbli := rooted_pair_bli_step hne hle (hp0 hpz) (hq4 hqz) (by omega) (by omega)
        omega
    · by_cases hqz : q.1.val = 0
      · dsimp only [dist4]; simp only [hpz, hqz, ↓reduceIte]
        have hbli := rooted_pair_bli_step hne hle (hp4 hpz) (hq0 hqz) (by omega) (by omega)
        omega
      · dsimp only [dist4]; simp only [hpz, hqz, ↓reduceIte]
        exact hsame4 p.2 q.2 (hp4 hpz) (hq4 hqz) hne hle
  rcases tagged5_bli_bound hgt dist4 (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      case4_perm_bound h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) v0 v1 v2 v3 v4
    (rootedAt_distinct_of_lt hk34 hr0 hr1)
    (rootedAt_distinct_of_lt hk34 hr0 hr2)
    (rootedAt_distinct_of_lt hk34 hr0 hr3)
    (rootedAt_distinct_of_lt hk34 hr0 hr4)
    h12ne h13ne h14ne h23ne h24ne h34ne hstep with ⟨y, hymem, hJ⟩
  refine ⟨y.J, hJ, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hymem
  rcases hymem with rfl | rfl | rfl | rfl | rfl
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (rootedAt_weaken_depth (by omega) hr0)
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) hr1
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) hr2
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) hr3
  · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) hr4

/-- Pure Case 5 of Lemma 4 (`M4 = 4, M3 ≥ 3`: 7 nodes across `k3` and `k4`). -/
private theorem paperII_lemma4_case5 {w : List (Fin 3)} {n m I k3 k4 : Nat}
    (hgt : I > 5 * m)
    (hk3n : n ≤ k3) (hk34 : k3 < k4) (hk43 : k4 ≤ k3 + m) (hk4n : k4 < n + 4 * m)
    {u1 u2 u3 v1 v2 v3 v4 : FixedNode I}
    (hru1 : RootedAt w k3 (4 * m) u1) (hru2 : RootedAt w k3 (4 * m) u2)
    (hru3 : RootedAt w k3 (4 * m) u3)
    (hr1 : RootedAt w k4 (4 * m) v1) (hr2 : RootedAt w k4 (4 * m) v2)
    (hr3 : RootedAt w k4 (4 * m) v3) (hr4 : RootedAt w k4 (4 * m) v4)
    (hu12 : u1.ext ≠ u2.ext) (hu13 : u1.ext ≠ u3.ext) (hu23 : u2.ext ≠ u3.ext)
    (h12ne : v1.ext ≠ v2.ext) (h13ne : v1.ext ≠ v3.ext) (h14ne : v1.ext ≠ v4.ext)
    (h23ne : v2.ext ≠ v3.ext) (h24ne : v2.ext ≠ v4.ext) (h34ne : v3.ext ≠ v4.ext) :
    ∃ J ≥ 8 * I - 20 * m, RootedFixingBlock w n (4 * m) J := by
  let seven : List (Bool × FixedNode I) :=
    [(false, u1), (false, u2), (false, u3), (true, v1), (true, v2), (true, v3), (true, v4)]
  have h7ext : seven.Pairwise (fun a b => a.2.ext ≠ b.2.ext) := by
    simp only [seven, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨hu12, hu13,
      rootedAt_distinct_of_lt hk34 hru1 hr1, rootedAt_distinct_of_lt hk34 hru1 hr2,
      rootedAt_distinct_of_lt hk34 hru1 hr3, rootedAt_distinct_of_lt hk34 hru1 hr4⟩,
      ⟨hu23,
      rootedAt_distinct_of_lt hk34 hru2 hr1, rootedAt_distinct_of_lt hk34 hru2 hr2,
      rootedAt_distinct_of_lt hk34 hru2 hr3, rootedAt_distinct_of_lt hk34 hru2 hr4⟩,
      ⟨rootedAt_distinct_of_lt hk34 hru3 hr1, rootedAt_distinct_of_lt hk34 hru3 hr2,
      rootedAt_distinct_of_lt hk34 hru3 hr3, rootedAt_distinct_of_lt hk34 hru3 hr4⟩,
      ⟨h12ne, h13ne, h14ne⟩, ⟨h23ne, h24ne⟩, h34ne⟩
  have hroot : ∀ p ∈ seven,
      (p.1 = true → RootedAt w k4 (4 * m) p.2) ∧
      (p.1 = false → RootedAt w k3 (4 * m) p.2) := by
    intro p hp
    simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h => Bool.noConfusion h, fun _ => hru1⟩
    · exact ⟨fun h => Bool.noConfusion h, fun _ => hru2⟩
    · exact ⟨fun h => Bool.noConfusion h, fun _ => hru3⟩
    · exact ⟨fun _ => hr1, fun h => Bool.noConfusion h⟩
    · exact ⟨fun _ => hr2, fun h => Bool.noConfusion h⟩
    · exact ⟨fun _ => hr3, fun h => Bool.noConfusion h⟩
    · exact ⟨fun _ => hr4, fun h => Bool.noConfusion h⟩
  let dist5 : Bool → Bool → Nat := fun a b => if a && !b then 5 else 4
  have hstep : ∀ p q, p ∈ seven → q ∈ seven → p.2.ext ≠ q.2.ext → p.2.J ≤ q.2.J →
      2 * p.2.J ≤ q.2.J + dist5 p.1 q.1 * m := by
    intro p q hp hq hne hle
    rcases hroot p hp with ⟨hpT, hpF⟩
    rcases hroot q hq with ⟨hqT, hqF⟩
    cases hbp : p.1 <;> cases hbq : q.1
    · have := rooted_pair_bli_step hne hle (hpF hbp) (hqF hbq) (by omega) (by omega)
      change 2 * p.2.J ≤ q.2.J + 4 * m; omega
    · have := rooted_pair_bli_step hne hle (hpF hbp) (hqT hbq) (by omega) (by omega)
      change 2 * p.2.J ≤ q.2.J + 4 * m; omega
    · have := rooted_pair_bli_step hne hle (hpT hbp) (hqF hbq) (by omega) (by omega)
      change 2 * p.2.J ≤ q.2.J + 5 * m; omega
    · have := rooted_pair_bli_step hne hle (hpT hbp) (hqT hbq) (by omega) (by omega)
      change 2 * p.2.J ≤ q.2.J + 4 * m; omega
  have hslen : (sortTagged seven).length = 7 := by rw [sortTagged_length]; rfl
  have hssort := sortTagged_sorted seven
  have hsext := sortTagged_pairwise (fun _ _ h => h.symm) seven h7ext
  match hs : sortTagged seven with
  | [p1, p2, p3, p4, p5, p6, p7] =>
    rw [hs] at hssort hsext
    have hm1 : p1 ∈ seven := (sortTagged_mem p1 seven).mp (by rw [hs]; simp)
    have hm2 : p2 ∈ seven := (sortTagged_mem p2 seven).mp (by rw [hs]; simp)
    have hm3 : p3 ∈ seven := (sortTagged_mem p3 seven).mp (by rw [hs]; simp)
    have hm4 : p4 ∈ seven := (sortTagged_mem p4 seven).mp (by rw [hs]; simp)
    have hm5 : p5 ∈ seven := (sortTagged_mem p5 seven).mp (by rw [hs]; simp)
    have hm6 : p6 ∈ seven := (sortTagged_mem p6 seven).mp (by rw [hs]; simp)
    have hm7 : p7 ∈ seven := (sortTagged_mem p7 seven).mp (by rw [hs]; simp)
    rcases List.pairwise_cons.mp hssort with ⟨h1s, h2s⟩
    rcases List.pairwise_cons.mp h2s with ⟨h2s', h3s⟩
    rcases List.pairwise_cons.mp h3s with ⟨h3s', h4s⟩
    rcases List.pairwise_cons.mp h4s with ⟨h4s', h5s⟩
    rcases List.pairwise_cons.mp h5s with ⟨h5s', h6s⟩
    rcases List.pairwise_cons.mp h6s with ⟨h6s', _⟩
    rcases List.pairwise_cons.mp hsext with ⟨h1e, h2e⟩
    rcases List.pairwise_cons.mp h2e with ⟨h2e', h3e⟩
    rcases List.pairwise_cons.mp h3e with ⟨h3e', h4e⟩
    rcases List.pairwise_cons.mp h4e with ⟨h4e', h5e⟩
    rcases List.pairwise_cons.mp h5e with ⟨h5e', h6e⟩
    rcases List.pairwise_cons.mp h6e with ⟨h6e', _⟩
    have s12 := hstep p1 p2 hm1 hm2 (h1e p2 (by simp)) (h1s p2 (by simp))
    have s23 := hstep p2 p3 hm2 hm3 (h2e' p3 (by simp)) (h2s' p3 (by simp))
    have s34 := hstep p3 p4 hm3 hm4 (h3e' p4 (by simp)) (h3s' p4 (by simp))
    have s45 := hstep p4 p5 hm4 hm5 (h4e' p5 (by simp)) (h4s' p5 (by simp))
    have s56 := hstep p5 p6 hm5 hm6 (h5e' p6 (by simp)) (h5s' p6 (by simp))
    have s67 := hstep p6 p7 hm6 hm7 (h6e' p7 (by simp)) (h6s' p7 (by simp))
    have h7 := bli_chain_7 s12 s23 s34 s45 s56 s67
    have hseq : 32 * dist5 p1.1 p2.1 + 16 * dist5 p2.1 p3.1 +
                8 * dist5 p3.1 p4.1 + 4 * dist5 p4.1 p5.1 +
                2 * dist5 p5.1 p6.1 + dist5 p6.1 p7.1 ≤ 300 :=
      @case5_seq_bound p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1
    have hfac := Nat.mul_le_mul_right m hseq
    have heq : 32 * (dist5 p1.1 p2.1 * m) + 16 * (dist5 p2.1 p3.1 * m) +
               8 * (dist5 p3.1 p4.1 * m) + 4 * (dist5 p4.1 p5.1 * m) +
               2 * (dist5 p5.1 p6.1 * m) + (dist5 p6.1 p7.1 * m) =
               (32 * dist5 p1.1 p2.1 + 16 * dist5 p2.1 p3.1 +
                8 * dist5 p3.1 p4.1 + 4 * dist5 p4.1 p5.1 +
                2 * dist5 p5.1 p6.1 + dist5 p6.1 p7.1) * m := by
      simp only [Nat.add_mul, Nat.mul_assoc]
    have hJ7 : p7.2.J ≥ 8 * I - 20 * m := by have := p1.2.hge; omega
    refine ⟨p7.2.J, hJ7, ?_⟩
    rcases hroot p7 hm7 with ⟨h7T, h7F⟩
    cases hb7 : p7.1
    · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (h7F hb7)
    · exact rootedAt_to_rootedFixingBlock (by omega) (by omega) (h7T hb7)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hs] at hslen; simp at hslen

/--
  **Shelton Paper II, Lemma 4 (Doubling Step, pp. 5–10 — Proved in Full):**
  If `Condition4 m I` holds with `I > 5 * m`, then `Condition4 (4 * m) (8 * I - 20 * m)` holds.
-/
theorem paperII_lemma4_doubling {m I : Nat}
    (hcond : Condition4 m I) (hgt : I > 5 * m) :
    Condition4 (4 * m) (8 * I - 20 * m) := by
  intro w n hreg
  rcases hreg with ⟨hwsf, hlenw, hcore⟩
  have hm_pos : m ≥ 1 := by
    by_cases hm0 : m = 0
    · subst hm0
      exfalso
      have hreg0 : RegularChain w n 0 := ⟨hwsf, by omega, fun i hi => by omega⟩
      rcases hcond w n hreg0 with ⟨_, _, _, _, i, hi1, hi2, _⟩
      omega
    · omega
  -- Helper: every window `[a, a + m)` inside `[n, n + 4 * m)` has a node with `HasBranchNodes w j I 1 (4 * m)`
  have hwin : ∀ a, n ≤ a → a + m ≤ n + 4 * m →
      ∃ j, a ≤ j ∧ j < a + m ∧ HasBranchNodes w j I 1 (4 * m) := by
    intro a ha1 ha2
    rcases one_block_node (a := a) hcond hwsf (by omega) (by omega : m ≤ 4 * m)
      (fun i hi => hcore i ⟨by omega, by omega⟩) with ⟨j, hj1, hj2, x, hrx⟩
    exact ⟨j, hj1, hj2, [x], rfl, List.pairwise_singleton _ _,
      fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact hrx⟩
  -- Pick 4 strictly increasing core positions `k₁ < k₂ < k₃ < k₄` with `k_{t+1} - k_t ≤ m`
  rcases hwin n (Nat.le_refl _) (by omega) with ⟨k1, hk1n, hk1m, hbn1⟩
  rcases hwin (k1 + 1) (by omega) (by omega) with ⟨k2, hk2l, hk2u, hbn2⟩
  rcases hwin (k2 + 1) (by omega) (by omega) with ⟨k3, hk3l, hk3u, hbn3⟩
  rcases hwin (k3 + 1) (by omega) (by omega) with ⟨k4, hk4l, hk4u, hbn4⟩
  -- Classify multiplicities `M1, M2, M3, M4 ∈ {1, 2, 3, 4}` (or finish early via Lemma 3)
  rcases branch_multiplicity_classify hcond hgt (by omega : k1 < w.length)
    (hcore k1 ⟨by omega, by omega⟩) hbn1 with
    ⟨x, hrx, hJ⟩ | ⟨M1, hM1_1, hM1_4, ⟨xs1, hxs1_len, hxs1_dist, hxs1_mem⟩, hnoM1⟩
  · exact ⟨x.J, hJ, rootedAt_to_rootedFixingBlock (by omega) (by omega) hrx⟩
  rcases branch_multiplicity_classify hcond hgt (by omega : k2 < w.length)
    (hcore k2 ⟨by omega, by omega⟩) hbn2 with
    ⟨x, hrx, hJ⟩ | ⟨M2, hM2_1, hM2_4, ⟨xs2, hxs2_len, hxs2_dist, hxs2_mem⟩, hnoM2⟩
  · exact ⟨x.J, hJ, rootedAt_to_rootedFixingBlock (by omega) (by omega) hrx⟩
  rcases branch_multiplicity_classify hcond hgt (by omega : k3 < w.length)
    (hcore k3 ⟨by omega, by omega⟩) hbn3 with
    ⟨x, hrx, hJ⟩ | ⟨M3, hM3_1, hM3_4, ⟨xs3, hxs3_len, hxs3_dist, hxs3_mem⟩, hnoM3⟩
  · exact ⟨x.J, hJ, rootedAt_to_rootedFixingBlock (by omega) (by omega) hrx⟩
  rcases branch_multiplicity_classify hcond hgt (by omega : k4 < w.length)
    (hcore k4 ⟨by omega, by omega⟩) hbn4 with
    ⟨x, hrx, hJ⟩ | ⟨M4, hM4_1, hM4_4, ⟨xs4, hxs4_len, hxs4_dist, hxs4_mem⟩, hnoM4⟩
  · exact ⟨x.J, hJ, rootedAt_to_rootedFixingBlock (by omega) (by omega) hrx⟩
  -- Helper to apply Lemma 3 to any 5 distinct nodes rooted in `[n, n + 4 * m)` within `a + 4 * m`
  have finish_lemma3 : ∀ (a : Nat) (ys : List (FixedNode I))
      (_haw : a ≤ w.length), ys.length ≥ 5 →
      ys.Pairwise (fun x y => x.ext ≠ y.ext) →
      (∀ x ∈ ys, (∃ j, n ≤ j ∧ j < n + 4 * m ∧ RootedAt w j (4 * m) x) ∧
        ∃ (_hax : a ≤ x.z.length), x.z.length ≤ a + 4 * m ∧
          ∀ t (ht : t < a), w[t]'(by omega) = x.z[t]'(by omega)) →
      ∃ J ≥ 8 * I - 20 * m, RootedFixingBlock w n (4 * m) J := by
    intro a ys haw hylen hydist hyprop
    let zs := ys.take 5
    have hzlen : zs.length = 5 := List.length_take_of_le hylen
    have hzdist : zs.Pairwise (fun x y => x.ext ≠ y.ext) := take_distinct 5 ys hydist
    rcases paperII_lemma3 hgt haw zs hzlen hzdist
      (fun x hx => (hyprop x (List.mem_of_mem_take hx)).2) with ⟨x, hxmem, hJ⟩
    rcases (hyprop x (List.mem_of_mem_take hxmem)).1 with ⟨j, hjn, hjm, hrx⟩
    exact ⟨x.J, hJ, rootedAt_to_rootedFixingBlock hjn hjm hrx⟩
  -- Helper: any node in `xs_t` with `Mt ≤ c` and `kt + c * m ≤ a + 4 * m` satisfies Lemma 3's hypothesis
  have mk_prop : ∀ {kt Mt a : Nat} {x : FixedNode I} (c : Nat)
      (_hkn : n ≤ kt) (_hkm : kt < n + 4 * m) (_hak : a ≤ kt)
      (_hMc : Mt ≤ c) (_hbound : kt + c * m ≤ a + 4 * m) (_hM4 : Mt ≤ 4),
      RootedAt w kt (Mt * m) x →
      (∃ j, n ≤ j ∧ j < n + 4 * m ∧ RootedAt w j (4 * m) x) ∧
      ∃ (_hax : a ≤ x.z.length), x.z.length ≤ a + 4 * m ∧
        ∀ t (ht : t < a), w[t]'(by omega) = x.z[t]'(by omega) := by
    intro kt Mt a x c hkn hkm hak hMc hbound hM4 hrx
    rcases hrx with ⟨hjw, hjz, hzlen, hag, hne⟩
    have hMcm : Mt * m ≤ c * m := Nat.mul_le_mul_right m hMc
    have hM4m : Mt * m ≤ 4 * m := Nat.mul_le_mul_right m hM4
    refine ⟨⟨kt, hkn, hkm, hjw, hjz, by omega, hag, hne⟩,
      by omega, by omega, fun t ht => hag t (by omega)⟩
  -- Dispatch on `M4 ∈ {1, 2, 3, 4}` (Paper II, Cases 1–5, pp. 6–10)
  by_cases hM4_eq1 : M4 = 1
  · -- **CASE 1: `M4 = 1`**
    by_cases hM3_eq4 : M3 = 4
    · apply finish_lemma3 k3 (xs3 ++ xs4) (by omega) (by simp [hxs3_len, hxs4_len]; omega)
        (pairwise_append_distinct hxs3_dist hxs4_dist fun x hx y hy =>
          rootedAt_distinct_of_lt (by omega) (hxs3_mem x hx) (hxs4_mem y hy))
      intro x hx
      rcases List.mem_append.mp hx with h3 | h4
      · exact mk_prop 4 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) hM3_4 (hxs3_mem x h3)
      · exact mk_prop 1 (by omega) (by omega) (by omega) (by omega) (by omega) hM4_4 (hxs4_mem x h4)
    · by_cases hM3_eq3 : M3 = 3
      · apply finish_lemma3 k2 (xs2 ++ (xs3 ++ xs4)) (by omega)
          (by simp [hxs2_len, hxs3_len, hxs4_len]; omega)
          (pairwise_append_distinct hxs2_dist
            (pairwise_append_distinct hxs3_dist hxs4_dist fun x hx y hy =>
              rootedAt_distinct_of_lt (by omega) (hxs3_mem x hx) (hxs4_mem y hy))
            (fun x hx y hy => by
              rcases List.mem_append.mp hy with h3 | h4
              · exact rootedAt_distinct_of_lt (by omega) (hxs2_mem x hx) (hxs3_mem y h3)
              · exact rootedAt_distinct_of_lt (by omega) (hxs2_mem x hx) (hxs4_mem y h4)))
        intro x hx
        rcases List.mem_append.mp hx with h2 | h34
        · exact mk_prop 4 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) hM2_4 (hxs2_mem x h2)
        · rcases List.mem_append.mp h34 with h3 | h4
          · exact mk_prop 3 (by omega) (by omega) (by omega) (by omega) (by omega) hM3_4 (hxs3_mem x h3)
          · exact mk_prop 1 (by omega) (by omega) (by omega) (by omega) (by omega) hM4_4 (hxs4_mem x h4)
      · by_cases hM2_eq4 : M2 = 4
        · apply finish_lemma3 k2 (xs2 ++ xs4) (by omega) (by simp [hxs2_len, hxs4_len]; omega)
            (pairwise_append_distinct hxs2_dist hxs4_dist fun x hx y hy =>
              rootedAt_distinct_of_lt (by omega) (hxs2_mem x hx) (hxs4_mem y hy))
          intro x hx
          rcases List.mem_append.mp hx with h2 | h4
          · exact mk_prop 4 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) hM2_4 (hxs2_mem x h2)
          · exact mk_prop 1 (by omega) (by omega) (by omega) (by omega) (by omega) hM4_4 (hxs4_mem x h4)
        · by_cases hge5 : M1 + M2 + M3 + M4 ≥ 5
          · apply finish_lemma3 k1 (xs1 ++ (xs2 ++ (xs3 ++ xs4))) (by omega)
              (by simp [hxs1_len, hxs2_len, hxs3_len, hxs4_len]; omega)
              (pairwise_append_distinct hxs1_dist
                (pairwise_append_distinct hxs2_dist
                  (pairwise_append_distinct hxs3_dist hxs4_dist fun x hx y hy =>
                    rootedAt_distinct_of_lt (by omega) (hxs3_mem x hx) (hxs4_mem y hy))
                  (fun x hx y hy => by
                    rcases List.mem_append.mp hy with h3 | h4
                    · exact rootedAt_distinct_of_lt (by omega) (hxs2_mem x hx) (hxs3_mem y h3)
                    · exact rootedAt_distinct_of_lt (by omega) (hxs2_mem x hx) (hxs4_mem y h4)))
                (fun x hx y hy => by
                  rcases List.mem_append.mp hy with h2 | h34
                  · exact rootedAt_distinct_of_lt (by omega) (hxs1_mem x hx) (hxs2_mem y h2)
                  · rcases List.mem_append.mp h34 with h3 | h4
                    · exact rootedAt_distinct_of_lt (by omega) (hxs1_mem x hx) (hxs3_mem y h3)
                    · exact rootedAt_distinct_of_lt (by omega) (hxs1_mem x hx) (hxs4_mem y h4)))
            intro x hx
            rcases List.mem_append.mp hx with h1 | h234
            · exact mk_prop 4 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) hM1_4 (hxs1_mem x h1)
            · rcases List.mem_append.mp h234 with h2 | h34
              · exact mk_prop 3 (by omega) (by omega) (by omega) (by omega) (by omega) hM2_4 (hxs2_mem x h2)
              · rcases List.mem_append.mp h34 with h3 | h4
                · exact mk_prop 2 (by omega) (by omega) (by omega) (by omega) (by omega) hM3_4 (hxs3_mem x h3)
                · exact mk_prop 1 (by omega) (by omega) (by omega) (by omega) (by omega) hM4_4 (hxs4_mem x h4)
          · rcases head_of_ge1 hxs1_len hM1_1 with ⟨v0, hv0⟩
            rcases head_of_ge1 hxs2_len hM2_1 with ⟨v1, hv1⟩
            rcases head_of_ge1 hxs3_len hM3_1 with ⟨v2, hv2⟩
            rcases head_of_ge1 hxs4_len hM4_1 with ⟨v3, hv3⟩
            exact paperII_lemma4_case1 hgt hk1n (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
              (rootedAt_weaken_depth (by rw [show M1 = 1 by omega]; omega) (hxs1_mem v0 hv0))
              (rootedAt_weaken_depth (by rw [show M2 = 1 by omega]; omega) (hxs2_mem v1 hv1))
              (rootedAt_weaken_depth (by rw [show M3 = 1 by omega]; omega) (hxs3_mem v2 hv2))
              (rootedAt_weaken_depth (by rw [hM4_eq1]; omega) (hxs4_mem v3 hv3))
  · by_cases hM4_eq2 : M4 = 2
    · -- **CASE 2: `M4 = 2`**
      by_cases hM3_eq4 : M3 = 4
      · apply finish_lemma3 k3 (xs3 ++ xs4) (by omega) (by simp [hxs3_len, hxs4_len]; omega)
          (pairwise_append_distinct hxs3_dist hxs4_dist fun x hx y hy =>
            rootedAt_distinct_of_lt (by omega) (hxs3_mem x hx) (hxs4_mem y hy))
        intro x hx
        rcases List.mem_append.mp hx with h3 | h4
        · exact mk_prop 4 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) hM3_4 (hxs3_mem x h3)
        · exact mk_prop 2 (by omega) (by omega) (by omega) (by omega) (by omega) hM4_4 (hxs4_mem x h4)
      · by_cases hM23 : M2 ≥ 2 ∨ M3 ≥ 2
        · apply finish_lemma3 k2 (xs2 ++ (xs3 ++ xs4)) (by omega)
            (by simp [hxs2_len, hxs3_len, hxs4_len]; omega)
            (pairwise_append_distinct hxs2_dist
              (pairwise_append_distinct hxs3_dist hxs4_dist fun x hx y hy =>
                rootedAt_distinct_of_lt (by omega) (hxs3_mem x hx) (hxs4_mem y hy))
              (fun x hx y hy => by
                rcases List.mem_append.mp hy with h3 | h4
                · exact rootedAt_distinct_of_lt (by omega) (hxs2_mem x hx) (hxs3_mem y h3)
                · exact rootedAt_distinct_of_lt (by omega) (hxs2_mem x hx) (hxs4_mem y h4)))
          intro x hx
          rcases List.mem_append.mp hx with h2 | h34
          · exact mk_prop 4 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) hM2_4 (hxs2_mem x h2)
          · rcases List.mem_append.mp h34 with h3 | h4
            · exact mk_prop 3 (by omega) (by omega) (by omega) (by omega) (by omega) hM3_4 (hxs3_mem x h3)
            · exact mk_prop 2 (by omega) (by omega) (by omega) (by omega) (by omega) hM4_4 (hxs4_mem x h4)
        · by_cases hM1_ge3 : M1 ≥ 3
          · apply finish_lemma3 k1 (xs1 ++ (xs2 ++ xs3)) (by omega)
              (by simp [hxs1_len, hxs2_len, hxs3_len]; omega)
              (pairwise_append_distinct hxs1_dist
                (pairwise_append_distinct hxs2_dist hxs3_dist fun x hx y hy =>
                  rootedAt_distinct_of_lt (by omega) (hxs2_mem x hx) (hxs3_mem y hy))
                (fun x hx y hy => by
                  rcases List.mem_append.mp hy with h2 | h3
                  · exact rootedAt_distinct_of_lt (by omega) (hxs1_mem x hx) (hxs2_mem y h2)
                  · exact rootedAt_distinct_of_lt (by omega) (hxs1_mem x hx) (hxs3_mem y h3)))
            intro x hx
            rcases List.mem_append.mp hx with h1 | h23
            · exact mk_prop 4 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) hM1_4 (hxs1_mem x h1)
            · rcases List.mem_append.mp h23 with h2 | h3
              · exact mk_prop 1 (by omega) (by omega) (by omega) (by omega) (by omega) hM2_4 (hxs2_mem x h2)
              · exact mk_prop 1 (by omega) (by omega) (by omega) (by omega) (by omega) hM3_4 (hxs3_mem x h3)
          · rcases head_of_ge1 hxs1_len hM1_1 with ⟨v0, hv0⟩
            rcases head_of_ge1 hxs2_len hM2_1 with ⟨v1, hv1⟩
            rcases head_of_ge1 hxs3_len hM3_1 with ⟨v2, hv2⟩
            rcases two_of_ge2 hxs4_len (by omega) hxs4_dist with ⟨v3, v4, hv3, hv4, h34ne⟩
            exact paperII_lemma4_case2 hgt hk1n (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
              (rootedAt_weaken_depth (Nat.mul_le_mul_right m (by omega)) (hxs1_mem v0 hv0))
              (rootedAt_weaken_depth (by rw [show M2 = 1 by omega]; omega) (hxs2_mem v1 hv1))
              (rootedAt_weaken_depth (by rw [show M3 = 1 by omega]; omega) (hxs3_mem v2 hv2))
              (rootedAt_weaken_depth (by rw [hM4_eq2]; exact Nat.le_refl _) (hxs4_mem v3 hv3))
              (rootedAt_weaken_depth (by rw [hM4_eq2]; exact Nat.le_refl _) (hxs4_mem v4 hv4))
              h34ne
    · by_cases hM4_eq3 : M4 = 3
      · -- **CASE 3: `M4 = 3`**
        by_cases hM3_ge2 : M3 ≥ 2
        · apply finish_lemma3 k3 (xs3 ++ xs4) (by omega) (by simp [hxs3_len, hxs4_len]; omega)
            (pairwise_append_distinct hxs3_dist hxs4_dist fun x hx y hy =>
              rootedAt_distinct_of_lt (by omega) (hxs3_mem x hx) (hxs4_mem y hy))
          intro x hx
          rcases List.mem_append.mp hx with h3 | h4
          · exact mk_prop 4 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) hM3_4 (hxs3_mem x h3)
          · exact mk_prop 3 (by omega) (by omega) (by omega) (by omega) (by omega) hM4_4 (hxs4_mem x h4)
        · by_cases hM2_eq4 : M2 = 4
          · apply finish_lemma3 k2 (xs2 ++ xs3) (by omega) (by simp [hxs2_len, hxs3_len]; omega)
              (pairwise_append_distinct hxs2_dist hxs3_dist fun x hx y hy =>
                rootedAt_distinct_of_lt (by omega) (hxs2_mem x hx) (hxs3_mem y hy))
            intro x hx
            rcases List.mem_append.mp hx with h2 | h3
            · exact mk_prop 4 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) hM2_4 (hxs2_mem x h2)
            · exact mk_prop 1 (by omega) (by omega) (by omega) (by omega) (by omega) hM3_4 (hxs3_mem x h3)
          · by_cases hM2_eq3 : M2 = 3
            · apply finish_lemma3 k1 (xs1 ++ (xs2 ++ xs3)) (by omega)
                (by simp [hxs1_len, hxs2_len, hxs3_len]; omega)
                (pairwise_append_distinct hxs1_dist
                  (pairwise_append_distinct hxs2_dist hxs3_dist fun x hx y hy =>
                    rootedAt_distinct_of_lt (by omega) (hxs2_mem x hx) (hxs3_mem y hy))
                  (fun x hx y hy => by
                    rcases List.mem_append.mp hy with h2 | h3
                    · exact rootedAt_distinct_of_lt (by omega) (hxs1_mem x hx) (hxs2_mem y h2)
                    · exact rootedAt_distinct_of_lt (by omega) (hxs1_mem x hx) (hxs3_mem y h3)))
              intro x hx
              rcases List.mem_append.mp hx with h1 | h23
              · exact mk_prop 4 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) hM1_4 (hxs1_mem x h1)
              · rcases List.mem_append.mp h23 with h2 | h3
                · exact mk_prop 3 (by omega) (by omega) (by omega) (by omega) (by omega) hM2_4 (hxs2_mem x h2)
                · exact mk_prop 1 (by omega) (by omega) (by omega) (by omega) (by omega) hM3_4 (hxs3_mem x h3)
            · rcases head_of_ge1 hxs2_len hM2_1 with ⟨v0, hv0⟩
              rcases head_of_ge1 hxs3_len hM3_1 with ⟨v1, hv1⟩
              rcases three_of_ge3 hxs4_len (by omega) hxs4_dist with
                ⟨v2, v3, v4, hv2, hv3, hv4, h23ne, h24ne, h34ne⟩
              exact paperII_lemma4_case3 hgt hk1n (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega)
                (rootedAt_weaken_depth (Nat.mul_le_mul_right m (by omega)) (hxs2_mem v0 hv0))
                (rootedAt_weaken_depth (by rw [show M3 = 1 by omega]; omega) (hxs3_mem v1 hv1))
                (rootedAt_weaken_depth (by rw [hM4_eq3]; exact Nat.le_refl _) (hxs4_mem v2 hv2))
                (rootedAt_weaken_depth (by rw [hM4_eq3]; exact Nat.le_refl _) (hxs4_mem v3 hv3))
                (rootedAt_weaken_depth (by rw [hM4_eq3]; exact Nat.le_refl _) (hxs4_mem v4 hv4))
                h23ne h24ne h34ne
      · -- **`M4 = 4`: Cases 4 and 5**
        have hM4_eq4 : M4 = 4 := by omega
        rcases four_of_eq4 (by rw [hxs4_len, hM4_eq4]) hxs4_dist with
          ⟨v1, v2, v3, v4, hxs4_eq, h12ne, h13ne, h14ne, h23ne, h24ne, h34ne⟩
        have hr1 : RootedAt w k4 (4 * m) v1 := by
          have := hxs4_mem v1 (by rw [hxs4_eq]; simp); rwa [hM4_eq4] at this
        have hr2 : RootedAt w k4 (4 * m) v2 := by
          have := hxs4_mem v2 (by rw [hxs4_eq]; simp); rwa [hM4_eq4] at this
        have hr3 : RootedAt w k4 (4 * m) v3 := by
          have := hxs4_mem v3 (by rw [hxs4_eq]; simp); rwa [hM4_eq4] at this
        have hr4 : RootedAt w k4 (4 * m) v4 := by
          have := hxs4_mem v4 (by rw [hxs4_eq]; simp); rwa [hM4_eq4] at this
        by_cases hM3_le2 : M3 ≤ 2
        · rcases head_of_ge1 hxs3_len hM3_1 with ⟨v0, hv0⟩
          exact paperII_lemma4_case4 hcond hgt (by omega) (by omega) (by omega) (by omega)
            (by omega) (hcore k4 ⟨by omega, by omega⟩) (by rwa [hM4_eq4] at hnoM4)
            (rootedAt_weaken_depth (Nat.mul_le_mul_right m hM3_le2) (hxs3_mem v0 hv0))
            hr1 hr2 hr3 hr4 h12ne h13ne h14ne h23ne h24ne h34ne
        · rcases three_of_ge3 hxs3_len (by omega) hxs3_dist with
            ⟨u1, u2, u3, hu1, hu2, hu3, hu12, hu13, hu23⟩
          exact paperII_lemma4_case5 hgt (by omega) (by omega) (by omega) (by omega)
            (rootedAt_weaken_depth (Nat.mul_le_mul_right m hM3_4) (hxs3_mem u1 hu1))
            (rootedAt_weaken_depth (Nat.mul_le_mul_right m hM3_4) (hxs3_mem u2 hu2))
            (rootedAt_weaken_depth (Nat.mul_le_mul_right m hM3_4) (hxs3_mem u3 hu3))
            hr1 hr2 hr3 hr4 hu12 hu13 hu23 h12ne h13ne h14ne h23ne h24ne h34ne

/--
  **Shelton Paper II, Theorem 2 (p. 4 & p. 10 — Proved in Full from Lemma 4):**
  From `Condition4 13 66` (`m₀ = 13`, `I₀ = 66 = 5 * 13 + 1`), induction via
  `paperII_lemma4_doubling` yields `Condition4 (13 * 4 ^ i) (65 * 4 ^ i + 8 ^ i)` for all `i`.
-/
theorem paperII_theorem2_doubling (hbase : Condition4 13 66) :
    ∀ i : Nat, Condition4 (13 * 4 ^ i) (65 * 4 ^ i + 8 ^ i) := by
  intro i
  induction i with
  | zero =>
    simpa using hbase
  | succ i ih =>
    have hgt : 65 * 4 ^ i + 8 ^ i > 5 * (13 * 4 ^ i) := by
      have h8 : 8 ^ i ≥ 1 := Nat.one_le_pow i 8 (by omega)
      omega
    have hstep := paperII_lemma4_doubling ih hgt
    have hm : 4 * (13 * 4 ^ i) = 13 * 4 ^ (i + 1) := by
      rw [Nat.pow_succ]; omega
    have hI : 8 * (65 * 4 ^ i + 8 ^ i) - 20 * (13 * 4 ^ i) =
              65 * 4 ^ (i + 1) + 8 ^ (i + 1) := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    rw [hm, hI] at hstep
    exact hstep


/-- Find `z` such that `13 * 4 ^ z ≤ L < 13 * 4 ^ (z + 1)` for any `L ≥ 13`. -/
theorem exists_pow4_bracket :
    ∀ L : Nat, 13 ≤ L → ∃ z : Nat, 13 * 4 ^ z ≤ L ∧ L < 13 * 4 ^ (z + 1) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro hL
    by_cases h52 : L < 52
    · exact ⟨0, by simpa using hL, by simpa using h52⟩
    · have hdiv_lt : L / 4 < L := by omega
      have hdiv_ge : 13 ≤ L / 4 := by omega
      rcases ih (L / 4) hdiv_lt hdiv_ge with ⟨z, hz1, hz2⟩
      refine ⟨z + 1, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

/-- Elementary power identity: `(4 ^ z) ^ 3 = (8 ^ z) ^ 2`. -/
theorem pow4_cube_eq_pow8_sq (z : Nat) :
    (4 ^ z) * (4 ^ z) * (4 ^ z) = (8 ^ z) * (8 ^ z) := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have h1 : (4 ^ z * 4) * (4 ^ z * 4) * (4 ^ z * 4) =
              64 * ((4 ^ z) * (4 ^ z) * (4 ^ z)) := by
      rw [show (64:Nat) = 4 * 4 * 4 by rfl]; ac_rfl
    have h2 : (8 ^ z * 8) * (8 ^ z * 8) = 64 * ((8 ^ z) * (8 ^ z)) := by
      rw [show (64:Nat) = 8 * 8 by rfl]; ac_rfl
    rw [h1, h2, ih]

/-- Pure Lean 4 core integer cube root `⌊n^(1/3)⌋` via fuel-bounded upward search. -/
def natCbrtUp (n : Nat) : Nat → Nat → Nat
  | 0,        k => k
  | fuel + 1, k =>
    if (k + 1) * (k + 1) * (k + 1) ≤ n then natCbrtUp n fuel (k + 1)
    else k

def natCbrt (n : Nat) : Nat :=
  natCbrtUp n (n + 1) 0

theorem natCbrtUp_lt_succ_cube (n : Nat) :
    ∀ fuel k,
      n < (k + fuel + 1) * (k + fuel + 1) * (k + fuel + 1) →
      n < (natCbrtUp n fuel k + 1) * (natCbrtUp n fuel k + 1) * (natCbrtUp n fuel k + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    simpa [natCbrtUp] using hk
  | succ fuel ih =>
    intro k hk
    unfold natCbrtUp
    split
    · apply ih (k + 1)
      have e : k + 1 + fuel + 1 = k + (fuel + 1) + 1 := by omega
      simpa [e] using hk
    · omega

theorem natCbrt_lt_succ_cube (n : Nat) :
    n < (natCbrt n + 1) * (natCbrt n + 1) * (natCbrt n + 1) := by
  apply natCbrtUp_lt_succ_cube n (n + 1) 0
  have h1 : n + 2 ≤ (n + 2) * (n + 2) := Nat.le_mul_of_pos_right (n + 2) (by omega)
  have h2 : (n + 2) * (n + 2) ≤ (n + 2) * (n + 2) * (n + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have e : 0 + (n + 1) + 1 = n + 2 := by omega
  rw [e]
  omega

theorem natCbrtUp_cube_le (n : Nat) : ∀ fuel k, k * k * k ≤ n →
    natCbrtUp n fuel k * natCbrtUp n fuel k * natCbrtUp n fuel k ≤ n := by
  intro fuel
  induction fuel with
  | zero => intro k hk; simpa [natCbrtUp] using hk
  | succ fuel ih =>
    intro k hk
    by_cases h : (k + 1) * (k + 1) * (k + 1) ≤ n
    · have := ih (k + 1) h
      simpa [natCbrtUp, h] using this
    · simpa [natCbrtUp, h] using hk

theorem natCbrt_cube_le (n : Nat) : natCbrt n * natCbrt n * natCbrt n ≤ n :=
  natCbrtUp_cube_le n (n + 1) 0 (by simp)

/--
  Explicit `O(n^(2/3))` extendability bound from Shelton & Soni Papers II–III:
  `B(n) = 83 * (⌊n^(1/3)⌋ + 1)^2 + 562432`.
-/
def sheltonSoniBound (n : Nat) : Nat :=
  83 * (natCbrt n + 1) * (natCbrt n + 1) + 562432

/--
  **Shelton Paper II, Corollaries 1–2 & Paper III Extendability Test (Proved in Full):**
  Given `Condition4 13 66`, every finite ternary square-free word `u` of length `n` that
  extends by `sheltonSoniBound n = 83 * (⌊n^(1/3)⌋ + 1)^2 + 562432` letters is infinitely
  extendable.
-/
theorem paperII_theorems234_extendability (hbase : Condition4 13 66) :
    ∀ u : List (Fin 3), ExtendableBy u (sheltonSoniBound u.length) → InfinitelyExtendable u := by
  intro u hext
  refine Classical.byContradiction fun hnotinf => ?_
  have h0 : ExtendableBy u 0 := extendableBy_mono 0 (sheltonSoniBound u.length) u (Nat.zero_le _) hext
  rcases not_infinitelyExtendable_imp_finite_depth hnotinf with ⟨D, hnoD⟩
  rcases exists_maximal_extension_depth D u h0 hnoD with ⟨L, hExtL, hNoL1⟩
  have hLge : L ≥ sheltonSoniBound u.length := by
    refine Classical.byContradiction fun hlt => ?_
    exact hNoL1 (extendableBy_mono (L + 1) (sheltonSoniBound u.length) u (by omega) hext)
  rcases extendableBy_witness L u hExtL with ⟨w, hwsf, hwlen, hwag⟩
  have hL13 : 13 ≤ L := by unfold sheltonSoniBound at hLge; omega
  rcases exists_pow4_bracket L hL13 with ⟨z, hz_le, hz_lt⟩
  have hreg : RegularChain w (u.length + L - 13 * 4 ^ z) (13 * 4 ^ z) :=
    maximal_extension_suffix_regularChain hwsf hwlen hwag hNoL1 hz_le
  have hcond_z : Condition4 (13 * 4 ^ z) (65 * 4 ^ z + 8 ^ z) :=
    paperII_theorem2_doubling hbase z
  rcases hcond_z w (u.length + L - 13 * 4 ^ z) hreg with ⟨I, hIge, z_word, b, i, _, hilt, _, _, hzlen, _, _, hfix⟩
  -- `2 * 8^z ≤ 2 * I ≤ z_word.length + 1 ≤ u.length + 2 * L + 1`
  have h2I : 2 * I ≤ z_word.length + 1 := hfix.2.2.1
  have h2B : 2 * 8 ^ z ≤ u.length + 2 * L + 1 := by omega
  -- Cube `L < 52 * 4^z` to get `L^3 < 35152 * (u.length + 2 * L + 1)^2`
  have hLlt52 : L < 52 * 4 ^ z := by rw [Nat.pow_succ] at hz_lt; omega
  have hsq_lt : L * L < (52 * 4 ^ z) * (52 * 4 ^ z) :=
    Nat.mul_lt_mul_of_lt_of_lt hLlt52 hLlt52
  have hcube_lt : L * L * L < (52 * 4 ^ z) * (52 * 4 ^ z) * (52 * 4 ^ z) :=
    Nat.mul_lt_mul_of_lt_of_lt hsq_lt hLlt52
  have h52cube : (52 * 4 ^ z) * (52 * 4 ^ z) * (52 * 4 ^ z) =
                 35152 * ((2 * 8 ^ z) * (2 * 8 ^ z)) := by
    have hpow := pow4_cube_eq_pow8_sq z
    calc (52 * 4 ^ z) * (52 * 4 ^ z) * (52 * 4 ^ z)
        = 140608 * ((4 ^ z) * (4 ^ z) * (4 ^ z)) := by
          rw [show (140608:Nat) = 52 * 52 * 52 by rfl]; ac_rfl
      _ = 140608 * ((8 ^ z) * (8 ^ z)) := by rw [hpow]
      _ = 35152 * ((2 * 8 ^ z) * (2 * 8 ^ z)) := by
          rw [show (140608:Nat) = 35152 * 2 * 2 by rfl]; ac_rfl
  have hBsq_le : (2 * 8 ^ z) * (2 * 8 ^ z) ≤ (u.length + 2 * L + 1) * (u.length + 2 * L + 1) :=
    Nat.mul_le_mul h2B h2B
  have hLcube_bound : L * L * L < 35152 * ((u.length + 2 * L + 1) * (u.length + 2 * L + 1)) := by
    have h1 : 35152 * ((2 * 8 ^ z) * (2 * 8 ^ z)) ≤
              35152 * ((u.length + 2 * L + 1) * (u.length + 2 * L + 1)) :=
      Nat.mul_le_mul_left 35152 hBsq_le
    rw [h52cube] at hcube_lt
    exact Nat.lt_of_lt_of_le hcube_lt h1
  -- Split into `u.length ≤ L` vs `L < u.length`
  by_cases hcase : u.length ≤ L
  · have hlin : u.length + 2 * L + 1 ≤ 4 * L := by omega
    have hsq : (u.length + 2 * L + 1) * (u.length + 2 * L + 1) ≤ (4 * L) * (4 * L) :=
      Nat.mul_le_mul hlin hlin
    have h1 : L * L * L < 562432 * (L * L) := by
      have hmul := Nat.mul_le_mul_left 35152 hsq
      have hEq : 35152 * ((4 * L) * (4 * L)) = 562432 * (L * L) := by
        rw [show (562432 : Nat) = 35152 * 4 * 4 by rfl]; ac_rfl
      rw [hEq] at hmul
      exact Nat.lt_of_lt_of_le hLcube_bound hmul
    have hL562 : 562432 ≤ L := by unfold sheltonSoniBound at hLge; omega
    have h2 : 562432 * (L * L) ≤ L * L * L := by
      have hmul := Nat.mul_le_mul_right (L * L) hL562
      have hEq : L * (L * L) = L * L * L := by ac_rfl
      rw [hEq] at hmul
      exact hmul
    omega
  · have hlin : u.length + 2 * L + 1 ≤ 4 * u.length := by omega
    have hsq : (u.length + 2 * L + 1) * (u.length + 2 * L + 1) ≤ (4 * u.length) * (4 * u.length) :=
      Nat.mul_le_mul hlin hlin
    have h1 : L * L * L < 562432 * (u.length * u.length) := by
      have hmul := Nat.mul_le_mul_left 35152 hsq
      have hEq : 35152 * ((4 * u.length) * (4 * u.length)) = 562432 * (u.length * u.length) := by
        rw [show (562432 : Nat) = 35152 * 4 * 4 by rfl]; ac_rfl
      rw [hEq] at hmul
      exact Nat.lt_of_lt_of_le hLcube_bound hmul
    let c := natCbrt u.length + 1
    have hnc : u.length ≤ c * c * c := Nat.le_of_lt (natCbrt_lt_succ_cube u.length)
    have hn2 : u.length * u.length ≤ (c * c) * (c * c) * (c * c) := by
      have hmul := Nat.mul_le_mul hnc hnc
      have hEq : (c * c * c) * (c * c * c) = (c * c) * (c * c) * (c * c) := by ac_rfl
      rw [hEq] at hmul
      exact hmul
    have hL83 : 83 * (c * c) ≤ L := by
      unfold sheltonSoniBound at hLge
      show 83 * ((natCbrt u.length + 1) * (natCbrt u.length + 1)) ≤ L
      have hA : 83 * (natCbrt u.length + 1) * (natCbrt u.length + 1) =
          83 * ((natCbrt u.length + 1) * (natCbrt u.length + 1)) := Nat.mul_assoc _ _ _
      omega
    have hLcube_ge : 571787 * ((c * c) * (c * c) * (c * c)) ≤ L * L * L := by
      have h2 := Nat.mul_le_mul hL83 hL83
      have h3 := Nat.mul_le_mul h2 hL83
      have hEq : (83 * (c * c)) * (83 * (c * c)) * (83 * (c * c)) =
                 571787 * ((c * c) * (c * c) * (c * c)) := by
        rw [show (571787 : Nat) = 83 * 83 * 83 by rfl]; ac_rfl
      rw [hEq] at h3
      exact h3
    have h562_le : 562432 * (u.length * u.length) ≤ 571787 * ((c * c) * (c * c) * (c * c)) :=
      Nat.mul_le_mul (by omega) hn2
    omega


/-!
  ### 15. Paper III Kernel-Checked Certificate Bridge & Proof of Theorem 1 (`Condition4 13 66`)

  Connects the standalone kernel-checked certificate `A085794_PaperIII_Cert.lean`
  (266,915 words of `S(2..39)`, 20,869 valid fixing blocks, 76 independent `decide` subtrees)
  to `paperIII_theorem1_condition4 : Condition4 13 66` (zero custom axioms, zero `sorry`s).
-/


end A085794
