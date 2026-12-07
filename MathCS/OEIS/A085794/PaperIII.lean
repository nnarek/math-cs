import MathCS.OEIS.A085794.CertBridge

namespace A085794

/-! #### 15D. Paper III Theorem 1: Blocking Lemma & Proof of `Condition4 13 66` -/

private theorem getElem_eq_of_eq {α : Type _} {l₁ l₂ : List α} (h : l₁ = l₂) {i j : Nat}
    (hi : i < l₁.length) (hj : j < l₂.length) (hij : i = j) :
    l₁[i]'hi = l₂[j]'hj := by
  subst h; subst hij; rfl

private theorem getElem_append_left_eq {α : Type _} {a b c : List α} (h : c = a ++ b)
    {i j : Nat} (hi : i < c.length) (hj : j < a.length) (hij : i = j) :
    c[i]'hi = a[j]'hj := by
  subst h; subst hij
  exact List.getElem_append_left hj

private theorem getElem_append_right_eq {α : Type _} {a b c : List α} (h : c = a ++ b)
    {i j : Nat} (hi : i < c.length) (hj : j < b.length) (hij : i = a.length + j) :
    c[i]'hi = b[j]'hj := by
  subst h; subst hij
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  congr 1; omega

private theorem getElem_append_singleton_last {α : Type _} {a c : List α} {x : α}
    (h : c = a ++ [x]) {i : Nat} (hi : i < c.length) (hei : i = a.length) :
    c[i]'hi = x := by
  subst h; subst hei
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem finSquareFree_take {u : List (Fin 3)} (k : Nat) (hsf : FinSquareFree u) :
    FinSquareFree (u.take k) :=
  finSquareFree_prefix (by rw [List.take_append_drop]; exact hsf)

private theorem list_eq_take_append_last {α : Type _} {v : List α} (hv : 1 ≤ v.length) :
    v = v.take (v.length - 1) ++ [v[v.length - 1]'(by omega)] := by
  have h1 : v.take (v.length - 1 + 1) = v.take (v.length - 1) ++ [v[v.length - 1]'(by omega)] :=
    List.take_succ_eq_append_getElem (by omega)
  rw [show v.length - 1 + 1 = v.length by omega, List.take_length] at h1
  exact h1

/-- If `u` is square-free and `u ++ [b]` is not square-free, then `b` is fixed at `u` by some period `p`. -/
theorem exists_fixesLetter_of_not_sf {u : List (Fin 3)} {b : Fin 3}
    (hsf : FinSquareFree u) (hnot : ¬ FinSquareFree (u ++ [b])) :
    ∃ p, FixesLetter u b p := by
  refine Classical.byContradiction fun hno => hnot ?_
  intro i p hp hle
  by_cases hend : i + 2 * p ≤ u.length
  · rcases hsf i p hp hend with ⟨k, hk, hne⟩
    refine ⟨k, hk, ?_⟩
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact hne
  · have hiEq : i = u.length + 1 - 2 * p := by simp at hle; omega
    refine Classical.byContradiction fun hall => hno ⟨p, hsf, hp, by simp at hle; omega, ?_⟩
    intro k hk _
    refine Classical.byContradiction fun hne => hall ⟨k, hk, ?_⟩
    intro heq
    apply hne
    exact (getElem_eq_of_eq rfl _ _ (by omega)).trans
      (heq.trans (getElem_eq_of_eq rfl _ _ (by omega)))

/--
  **Core Blocking Lemma (Paper III, Section 3):**
  Suppose `pref ++ v` is square-free, `v` has a 13-letter square-free extension `ext`
  (so `FinSquareFree (v ++ ext)`), while `pref ++ v` is NOT 13-extendable.
  Then along `ext` there is a first step `r < 13` where `u* = pref ++ v ++ ext.take r`
  fixes `ext[r]` with period `I*` satisfying `2 * I* > v.length + r + 1`.
-/
theorem cf_witness_forces_block {pref v ext : List (Fin 3)}
    (hsfPV : FinSquareFree (pref ++ v))
    (hsfVE : FinSquareFree (v ++ ext))
    (hnotExt : ¬ ExtendableBy (pref ++ v) ext.length) :
    ∃ (r : Nat) (hr : r < ext.length) (Istar : Nat),
      FixesLetter (pref ++ v ++ ext.take r) (ext[r]'hr) Istar ∧
      2 * Istar > v.length + r + 1 := by
  have hex : ∃ r, ∃ (hr : r < ext.length),
      FinSquareFree (pref ++ v ++ ext.take r) ∧ ¬ FinSquareFree (pref ++ v ++ ext.take r ++ [ext[r]'hr]) := by
    have hnotFull : ¬ FinSquareFree (pref ++ v ++ ext) := fun h =>
      hnotExt (cert_extendableBy_of_sf_append ext (pref ++ v) h)
    have aux : ∀ k, k ≤ ext.length → ¬ FinSquareFree (pref ++ v ++ ext.take k) →
        ∃ r, ∃ (hr : r < ext.length),
          FinSquareFree (pref ++ v ++ ext.take r) ∧ ¬ FinSquareFree (pref ++ v ++ ext.take r ++ [ext[r]'hr]) := by
      intro k
      induction k with
      | zero => intro _ h; exact absurd (by simpa using hsfPV) h
      | succ k ih =>
        intro hk hnotk
        by_cases hsfk : FinSquareFree (pref ++ v ++ ext.take k)
        · refine ⟨k, by omega, hsfk, ?_⟩
          have htakeS : ext.take (k + 1) = ext.take k ++ [ext[k]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [htakeS, ← List.append_assoc] at hnotk
          exact hnotk
        · exact ih (by omega) hsfk
    exact aux ext.length (Nat.le_refl _) (by simpa using hnotFull)
  rcases hex with ⟨r, hr, hsfR, hnotR⟩
  rcases exists_fixesLetter_of_not_sf hsfR hnotR with ⟨Istar, hfix⟩
  refine ⟨r, hr, Istar, hfix, ?_⟩
  refine Classical.byContradiction fun hle => ?_
  -- If 2 * Istar ≤ v.length + r + 1, the square lies entirely inside `v ++ ext.take (r + 1)`, contradicting `hsfVE`!
  rcases hfix with ⟨_, hp, _, hsq⟩
  have hlenR : (pref ++ v ++ ext.take r).length = pref.length + v.length + r := by
    simp [List.length_take_of_le (by omega : r ≤ ext.length)]; omega
  have hsub : FinSquareFree (v ++ ext.take (r + 1)) := by
    have hsp : (v ++ ext.take (r + 1)) ++ ext.drop (r + 1) = v ++ ext := by
      rw [List.append_assoc, List.take_append_drop]
    exact finSquareFree_prefix (by rw [hsp]; exact hsfVE)
  have hlenSub : (v ++ ext.take (r + 1)).length = v.length + r + 1 := by
    simp [List.length_take_of_le (by omega : r + 1 ≤ ext.length)]; omega
  rcases hsub (v.length + r + 1 - 2 * Istar) Istar hp (by omega) with ⟨k, hk, hne⟩
  have hsqk := hsq k hk (by omega)
  have htakeS : ext.take (r + 1) = ext.take r ++ [ext[r]'hr] := List.take_succ_eq_append_getElem hr
  have hfullEq : pref ++ v ++ ext.take r ++ [ext[r]'hr] = pref ++ (v ++ ext.take (r + 1)) := by
    rw [htakeS, List.append_assoc, List.append_assoc]
  apply hne
  have hL := getElem_append_right_eq hfullEq
    (i := (pref ++ v ++ ext.take r).length + 1 - 2 * Istar + k)
    (j := v.length + r + 1 - 2 * Istar + k) (by simp; omega) (by omega) (by omega)
  have hR := getElem_append_right_eq hfullEq
    (i := (pref ++ v ++ ext.take r).length + 1 - Istar + k)
    (j := v.length + r + 1 - 2 * Istar + Istar + k) (by simp; omega) (by omega) (by omega)
  exact hL.symm.trans (hsqk.trans hR)

/--
  **Unified Blocking Lemma for `pref ++ v`:**
  Handles both `FinSquareFree (pref ++ v)` and `¬ FinSquareFree (pref ++ v)` in one lemma.
-/
theorem cf_prefix_forces_block {pref v : List (Fin 3)}
    (hv1 : 1 ≤ v.length)
    (hsfInit : FinSquareFree (pref ++ v.take (v.length - 1)))
    (hextV : ExtendableBy v 13)
    (hnot13 : ¬ ExtendableBy (pref ++ v) 13) :
    ∃ (uS : List (Fin 3)) (cS : Fin 3) (Istar : Nat),
      FixesLetter uS cS Istar ∧
      ∃ (_hge : pref.length + v.length - 1 ≤ uS.length),
        uS.length ≤ pref.length + v.length + 12 ∧
        2 * Istar > uS.length + 1 - pref.length ∧
        ∀ j (hj : j < pref.length + v.length),
          (uS ++ [cS])[j]'(by simp; omega) = (pref ++ v)[j]'(by simp; omega) := by
  by_cases hsfPV : FinSquareFree (pref ++ v)
  · rcases extendableBy_witness 13 v hextV with ⟨wV, hwV_sf, hwV_len, hwV_ag⟩
    let ext := wV.drop v.length
    have hextLen : ext.length = 13 := by simp [ext, List.length_drop, hwV_len]
    have hsfVE : FinSquareFree (v ++ ext) := by
      have hEq : v ++ ext = wV := by
        apply List.ext_getElem
        · simp [ext, List.length_drop, hwV_len]
        · intro j hj1 hj2
          by_cases hjv : j < v.length
          · rw [List.getElem_append_left hjv]; exact (hwV_ag j hjv).symm
          · rw [List.getElem_append_right (by omega)]
            simp only [ext, List.getElem_drop]
            congr 1; omega
      rw [hEq]; exact hwV_sf
    rcases cf_witness_forces_block hsfPV hsfVE (by rw [hextLen]; exact hnot13) with ⟨r, hr, Istar, hfixS, h2Is⟩
    have hUlen : (pref ++ v ++ ext.take r).length = pref.length + v.length + r := by
      simp [List.length_take_of_le (by omega : r ≤ ext.length)]; omega
    refine ⟨pref ++ v ++ ext.take r, ext[r]'hr, Istar, hfixS, by omega, by omega, by omega, ?_⟩
    intro j hj
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp; omega)]
  · let vInit := v.take (v.length - 1)
    let vLast := v[v.length - 1]'(by omega)
    have hvEq : v = vInit ++ [vLast] := list_eq_take_append_last hv1
    have hPV_eq : (pref ++ vInit) ++ [vLast] = pref ++ v := by
      rw [List.append_assoc, ← hvEq]
    have hnotTake : ¬ FinSquareFree ((pref ++ vInit) ++ [vLast]) := by rwa [hPV_eq]
    rcases exists_fixesLetter_of_not_sf hsfInit hnotTake with ⟨Istar, hfixS⟩
    have hUlen : (pref ++ vInit).length = pref.length + v.length - 1 := by
      simp [vInit, List.length_take_of_le (by omega : v.length - 1 ≤ v.length)]; omega
    have h2Is : 2 * Istar > v.length := by
      refine Classical.byContradiction fun hle => ?_
      have hsfV : FinSquareFree v := extendableBy_zero_of 13 v hextV
      rcases hfixS with ⟨_, hIp, _, hsq⟩
      rcases hsfV (v.length - 2 * Istar) Istar hIp (by omega) with ⟨k, hk, hne⟩
      have hsqk := hsq k hk (by omega)
      apply hne
      have hL := getElem_append_right_eq hPV_eq
        (i := (pref ++ vInit).length + 1 - 2 * Istar + k)
        (j := v.length - 2 * Istar + k) (by simp [vInit]; omega) (by omega) (by omega)
      have hR := getElem_append_right_eq hPV_eq
        (i := (pref ++ vInit).length + 1 - Istar + k)
        (j := v.length - 2 * Istar + Istar + k) (by simp [vInit]; omega) (by omega) (by omega)
      exact hL.symm.trans (hsqk.trans hR)
    refine ⟨pref ++ vInit, vLast, Istar, hfixS, by omega, by omega, by omega, ?_⟩
    intro j hj
    exact getElem_eq_of_eq hPV_eq _ _ rfl

/-- Extract the periodic suffix `x` (length `p`) from `FixesLetter u b p`, proving `u = pref ++ (x ++ x.take (p - 1))`. -/
theorem fixesLetter_suffix_decomp {u : List (Fin 3)} {b : Fin 3} {p : Nat}
    (hfix : FixesLetter u b p) :
    ∃ (pref x : List (Fin 3)) (_hxlen : x.length = p),
      u = pref ++ (x ++ x.take (p - 1)) ∧
      FinSquareFree (x ++ x.take (p - 1)) ∧
      x[p - 1]'(by rcases hfix with ⟨_, hp, _, _⟩; omega) = b := by
  rcases hfix with ⟨hsf, hp, hlen, hsq⟩
  let s0 := u.length + 1 - 2 * p
  let pref := u.take s0
  let x := (u.drop s0).take p
  have hxlen : x.length = p := by
    simp [x, List.length_take, List.length_drop]; omega
  have hsufEq : u.drop s0 = x ++ x.take (p - 1) := by
    apply List.ext_getElem
    · simp [x, List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      by_cases hip : i < p
      · rw [List.getElem_append_left (by omega)]
        simp [x, List.getElem_take, List.getElem_drop]
      · rw [List.getElem_append_right (by omega)]
        have hi_lt : i < 2 * p - 1 := by simp [s0] at hi1; omega
        have hper := fixesLetter_periodic_suffix ⟨hsf, hp, hlen, hsq⟩ (i - p) (by omega)
        rw [List.getElem_drop, List.getElem_take]
        have hix : i - x.length = i - p := by omega
        have hR : x[i - x.length]'(by omega) = u[s0 + (i - p)]'(by omega) :=
          (getElem_eq_of_eq rfl (by omega) (by omega) hix).trans
            (by simp only [x, List.getElem_take, List.getElem_drop])
        rw [hR]
        exact (getElem_eq_of_eq rfl _ _ (by omega : s0 + i = u.length + 1 - p + (i - p))).trans
          (hper.symm.trans (getElem_eq_of_eq rfl _ _ (by omega : u.length + 1 - 2 * p + (i - p) = s0 + (i - p))))
  have huEq : u = pref ++ (x ++ x.take (p - 1)) := by
    rw [← hsufEq]; exact (List.take_append_drop s0 u).symm
  have hsfX2 : FinSquareFree (x ++ x.take (p - 1)) := by
    rw [← hsufEq]; exact finSquareFree_drop s0 hsf
  have hlast : x[p - 1]'(by omega) = b := by
    have hl := fixesLetter_last_eq ⟨hsf, hp, hlen, hsq⟩
    simp only [x, List.getElem_take, List.getElem_drop]
    have hidx : s0 + (p - 1) = u.length - p := by omega
    simpa [hidx] using hl
  exact ⟨pref, x, hxlen, huEq, hsfX2, hlast⟩

/-- Convenience wrapper around `extendableBy_of_prefix_extension` when `v` is square-free
    (`ExtendableBy v 0`) and extends `u` by `d` letters. -/
theorem extendableBy_of_sf_extension (d : Nat) (u v : List (Fin 3))
    (hsf : FinSquareFree v) (hlen : v.length = u.length + d)
    (hagree : ∀ j (hj : j < u.length), v[j]'(by omega) = u[j]'hj) :
    ExtendableBy u d := by
  simpa using extendableBy_of_prefix_extension d 0 u v hlen hagree hsf

/-- Every non-empty subrange `[a, b) ⊆ [n, n + 13)` of a regular chain has a rooted fixing block of length `≥ 2`. -/
theorem regularChain_range_has_rooted_ge2 {w : List (Fin 3)} {n a b : Nat}
    (hreg : RegularChain w n 13) (ha : n ≤ a) (hab : a < b) (hb : b ≤ n + 13) :
    ∃ (z : List (Fin 3)) (c : Fin 3) (i I : Nat),
      a ≤ i ∧ i < b ∧
      ∃ (_hiw : i < w.length) (_hiz : i ≤ z.length),
      z.length ≤ i + 13 ∧
      (∀ j (hj : j < i), w[j]'(by omega) = z[j]'(by omega)) ∧
      (z ++ [c])[i]'(by simp; omega) ≠ w[i]'(by omega) ∧
      FixesLetter z c I ∧ I ≥ 2 := by
  rcases hreg with ⟨hwsf, hwlen, hnoCF⟩
  have haw : a < w.length := by omega
  -- Pick a' ≠ w[a] (and if a > 0, also a' ≠ w[a - 1] so any fixing block has period ≥ 2)
  have hexA : ∃ a' : Fin 3, a' ≠ w[a]'haw ∧ (∀ ha0 : 0 < a, a' ≠ w[a - 1]'(by omega)) := by
    by_cases ha0 : 0 < a
    · exact ⟨A085794Cert.other3 (w[a]'haw) (w[a - 1]'(by omega)),
        cert_other3_ne_left _ _, fun _ => cert_other3_ne_right _ _⟩
    · exact ⟨A085794Cert.other3 (w[a]'haw) (w[a]'haw), cert_other3_ne_left _ _, fun h => absurd h ha0⟩
  rcases hexA with ⟨a', ha'ne, ha'prev⟩
  have hnot13 := hnoCF a ⟨ha, by omega⟩ a' ha'ne
  by_cases hsf0 : FinSquareFree (w.take a ++ [a'])
  · have h0 : ExtendableBy (w.take a ++ [a']) 0 := hsf0
    rcases exists_maximal_extension_depth 13 (w.take a ++ [a']) h0 hnot13 with ⟨d, hExtd, hNod1⟩
    have hd13 : d < 13 := by
      refine Classical.byContradiction fun hge => hnot13 (extendableBy_mono 13 d _ (by omega) hExtd)
    rcases extendableBy_witness d (w.take a ++ [a']) hExtd with ⟨z, hzsf, hzlen, hzag⟩
    have htakeLen : (w.take a ++ [a']).length = a + 1 := by simp [List.length_take_of_le (by omega : a ≤ w.length)]
    -- At dead end `z`, choose `c ≠ z[z.length - 1]`, which must be fixed with period `I ≥ 2`
    let lastZ := z[z.length - 1]'(by omega)
    let c := A085794Cert.other3 lastZ lastZ
    have hcne : c ≠ lastZ := cert_other3_ne_left _ _
    have hnotC : ¬ FinSquareFree (z ++ [c]) := by
      intro hsfc
      apply hNod1
      apply extendableBy_of_sf_extension (d + 1) (w.take a ++ [a']) (z ++ [c]) hsfc (by simp; omega)
      intro j hj
      rw [List.getElem_append_left (by omega)]
      exact hzag j hj
    rcases exists_fixesLetter_of_not_sf hzsf hnotC with ⟨I, hfix⟩
    have hI2 : I ≥ 2 := by
      have hIp := hfix.2.1
      by_cases hI1 : I = 1
      · subst hI1
        have hlast := fixesLetter_last_eq hfix
        exact absurd hlast.symm hcne
      · omega
    refine ⟨z, c, a, I, Nat.le_refl _, hab, haw, by omega, by omega, ?_, ?_, hfix, hI2⟩
    · intro j hj
      have h1 := hzag j (by rw [htakeLen]; omega)
      rw [List.getElem_append_left (by simp [List.length_take_of_le (by omega : a ≤ w.length)]; omega),
          List.getElem_take] at h1
      exact h1.symm
    · have h1 := hzag a (by rw [htakeLen]; omega)
      rw [List.getElem_append_right (by simp [List.length_take_of_le (by omega : a ≤ w.length)])] at h1
      simp only [List.length_take_of_le (by omega : a ≤ w.length), Nat.sub_self, List.getElem_cons_zero] at h1
      rw [List.getElem_append_left (by omega)]
      exact fun heq => ha'ne (h1.symm.trans heq)
  · -- `w.take a ++ [a']` is already not square-free!
    have hsfTake : FinSquareFree (w.take a) := finSquareFree_take a hwsf
    rcases exists_fixesLetter_of_not_sf hsfTake hsf0 with ⟨I, hfix⟩
    have hI2 : I ≥ 2 := by
      have hIp := hfix.2.1
      have hIlen := hfix.2.2.1
      by_cases hI1 : I = 1
      · subst hI1
        have hlast := fixesLetter_last_eq hfix
        have hta : (w.take a).length = a := List.length_take_of_le (by omega)
        have ha0 : 0 < a := by omega
        have hEq : (w.take a)[(w.take a).length - 1]'(by omega) = w[a - 1]'(by omega) := by
          rw [List.getElem_take]; congr 1; omega
        rw [hEq] at hlast
        exact absurd hlast.symm (ha'prev ha0)
      · omega
    refine ⟨w.take a, a', a, I, Nat.le_refl _, hab, haw,
            by simp [List.length_take_of_le (by omega : a ≤ w.length)],
            by simp [List.length_take_of_le (by omega : a ≤ w.length)], ?_, ?_, hfix, hI2⟩
    · intro j hj; simp [List.getElem_take]
    · rw [List.getElem_append_right (by simp [List.length_take_of_le (by omega : a ≤ w.length)])]
      simp [List.length_take_of_le (by omega : a ≤ w.length), ha'ne]

/-- Bounded maximal rooted fixing block in a subrange `[a, b) ⊆ [n, n + 13)` when all rooted blocks have `I ≤ 65`. -/
theorem exists_maximal_rooted_in_range {w : List (Fin 3)} {n a b : Nat}
    (hreg : RegularChain w n 13) (ha : n ≤ a) (hab : a < b) (hb : b ≤ n + 13)
    (hbound : ∀ I, RootedFixingBlock w n 13 I → I ≤ 65) :
    ∃ (z : List (Fin 3)) (c : Fin 3) (i I : Nat),
      a ≤ i ∧ i < b ∧ 2 ≤ I ∧ I ≤ 65 ∧
      ∃ (_hiw : i < w.length) (_hiz : i ≤ z.length),
      z.length ≤ i + 13 ∧
      (∀ j (hj : j < i), w[j]'(by omega) = z[j]'(by omega)) ∧
      (z ++ [c])[i]'(by simp; omega) ≠ w[i]'(by omega) ∧
      FixesLetter z c I ∧
      (∀ z' c' i' I', a ≤ i' → i' < b →
        ∀ (_hiw' : i' < w.length) (_hiz' : i' ≤ z'.length),
        z'.length ≤ i' + 13 →
        (∀ j (hj : j < i'), w[j]'(by omega) = z'[j]'(by omega)) →
        (z' ++ [c'])[i']'(by simp; omega) ≠ w[i']'(by omega) →
        FixesLetter z' c' I' → I' ≤ I) := by
  let P (M : Nat) : Prop :=
    ∃ (z : List (Fin 3)) (c : Fin 3) (i : Nat),
      a ≤ i ∧ i < b ∧
      ∃ (_hiw : i < w.length) (_hiz : i ≤ z.length),
      z.length ≤ i + 13 ∧
      (∀ j (hj : j < i), w[j]'(by omega) = z[j]'(by omega)) ∧
      (z ++ [c])[i]'(by simp; omega) ≠ w[i]'(by omega) ∧
      FixesLetter z c M
  have hPbound : ∀ M, P M → M ≤ 65 := by
    intro M ⟨z, c, i, hai, hib, hiw, hiz, hzle, hag, hdiff, hfix⟩
    exact hbound M ⟨z, c, i, by omega, by omega, hiw, hiz, hzle, hag, hdiff, hfix⟩
  rcases regularChain_range_has_rooted_ge2 hreg ha hab hb with
    ⟨z0, c0, i0, I0, ha0, hb0, hiw0, hiz0, hzle0, hag0, hdiff0, hfix0, hI0ge2⟩
  have hexMax : ∀ gap, ∀ M, P M → 65 - M ≤ gap → ∃ Mmax ≥ M, P Mmax ∧ ∀ M', P M' → M' ≤ Mmax := by
    intro gap
    induction gap with
    | zero =>
      intro M hPM hgap
      refine ⟨M, Nat.le_refl _, hPM, fun M' hPM' => ?_⟩
      have h1 := hPbound M' hPM'
      have h2 := hPbound M hPM
      omega
    | succ gap ih =>
      intro M hPM hgap
      by_cases hgt : ∃ M', M' > M ∧ P M'
      · rcases hgt with ⟨M', hM'gt, hPM'⟩
        rcases ih M' hPM' (by omega) with ⟨Mmax, hge, hPMmax, hmax⟩
        exact ⟨Mmax, by omega, hPMmax, hmax⟩
      · refine ⟨M, Nat.le_refl _, hPM, fun M' hPM' => ?_⟩
        refine Classical.byContradiction fun hlt => hgt ⟨M', by omega, hPM'⟩
  have hP0 : P I0 := ⟨z0, c0, i0, ha0, hb0, hiw0, hiz0, hzle0, hag0, hdiff0, hfix0⟩
  rcases hexMax 65 I0 hP0 (by omega) with ⟨Imax, hImaxGe, ⟨z, c, i, hai, hib, hiw, hiz, hzle, hag, hdiff, hfix⟩, hmax⟩
  refine ⟨z, c, i, Imax, hai, hib, by omega, hPbound Imax ⟨z, c, i, hai, hib, hiw, hiz, hzle, hag, hdiff, hfix⟩,
          hiw, hiz, hzle, hag, hdiff, hfix, ?_⟩
  intro z' c' i' I' hai' hib' hiw' hiz' hzle' hag' hdiff' hfix'
  exact hmax I' ⟨z', c', i', hai', hib', hiw', hiz', hzle', hag', hdiff', hfix'⟩

/-! #### 15E. Primitive Fixing Blocks & Complete Proof of Paper III Theorem 1 (`Condition4 13 66`) -/

/-- A square-free word `u` with no 13-CF symbol in the index range `[lo, hi)`. -/
def ChainNoCF (u : List (Fin 3)) (lo hi : Nat) : Prop :=
  FinSquareFree u ∧ ∃ (_hulen : hi ≤ u.length),
  ∀ i (_hi : lo ≤ i ∧ i < hi), ∀ a' : Fin 3, a' ≠ u[i]'(by omega) → ¬ ExtendableBy (u.take i ++ [a']) 13

theorem regularChain_to_chainNoCF {w : List (Fin 3)} {n : Nat}
    (hreg : RegularChain w n 13) : ChainNoCF w n (n + 13) :=
  hreg

theorem chainNoCF_sub {u : List (Fin 3)} {lo hi lo' hi' : Nat}
    (h : ChainNoCF u lo hi) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : ChainNoCF u lo' hi' := by
  rcases h with ⟨hsf, hlen, hno⟩
  exact ⟨hsf, by omega, fun i hi' a' hne => hno i ⟨by omega, by omega⟩ a' hne⟩

theorem chainNoCF_branch {w zC : List (Fin 3)} {n kstar : Nat}
    (hreg : RegularChain w n 13)
    (hk_ge : n ≤ kstar) (hk_lt : kstar < n + 13)
    (hsfZ : FinSquareFree zC) (hkZ : kstar < zC.length)
    (hag : ∀ j (hj : j < kstar), w[j]'(by rcases hreg with ⟨_, hlen, _⟩; omega) = zC[j]'(by omega))
    (hdiff : zC[kstar]'hkZ ≠ w[kstar]'(by rcases hreg with ⟨_, hlen, _⟩; omega)) :
    ChainNoCF zC (kstar + 1) zC.length := by
  rcases hreg with ⟨_, hwlen, hnoCF⟩
  refine ⟨hsfZ, Nat.le_refl _, fun i hi a' hne hext => ?_⟩
  apply hnoCF kstar ⟨hk_ge, hk_lt⟩ (zC[kstar]'hkZ) hdiff
  rcases extendableBy_witness 13 _ hext with ⟨uEnd, huSf, huLen, huAg⟩
  have hTakeLen : (w.take kstar ++ [zC[kstar]'hkZ]).length = kstar + 1 := by
    simp [List.length_take_of_le (by omega : kstar ≤ w.length)]
  have hUge : kstar + 1 + 13 ≤ uEnd.length := by
    simp [List.length_take_of_le (by omega : i ≤ zC.length)] at huLen; omega
  apply extendableBy_of_sf_extension 13 (w.take kstar ++ [zC[kstar]'hkZ]) (uEnd.take (kstar + 1 + 13))
    (finSquareFree_take (kstar + 1 + 13) huSf)
    (by rw [List.length_take_of_le hUge, hTakeLen])
  intro j hj
  rw [List.getElem_take]
  have hj1 : j < kstar + 1 := by rw [hTakeLen] at hj; exact hj
  have hji : j < (zC.take i ++ [a']).length := by
    simp [List.length_take_of_le (by omega : i ≤ zC.length)]; omega
  rw [huAg j hji, List.getElem_append_left (by simp [List.length_take_of_le (by omega : i ≤ zC.length)]; omega),
      List.getElem_take]
  by_cases hjk : j < kstar
  · rw [List.getElem_append_left (by simp [List.length_take_of_le (by omega : kstar ≤ w.length)]; omega),
        List.getElem_take, hag j hjk]
  · have hjEq : j = kstar := by omega
    subst j
    rw [List.getElem_append_right (by simp [List.length_take_of_le (by omega : kstar ≤ w.length)])]
    simp [List.length_take_of_le (by omega : kstar ≤ w.length)]

/-- A fixing block `(z, c, i, I)` rooted in `u[lo .. hi)` satisfying a predicate `P i`. -/
def RootedInChain (u : List (Fin 3)) (lo hi : Nat) (P : Nat → Prop)
    (z : List (Fin 3)) (c : Fin 3) (i I : Nat) : Prop :=
  lo ≤ i ∧ i < hi ∧ P i ∧ 2 ≤ I ∧
  ∃ (_hiu : i < u.length) (_hiz : i ≤ z.length),
    z.length ≤ i + 13 ∧
    (∀ j (hj : j < i), u[j]'(by omega) = z[j]'(by omega)) ∧
    (z ++ [c])[i]'(by simp; omega) ≠ u[i]'(by omega) ∧
    FixesLetter z c I

/-- Starting index `s0 = z.length + 1 - 2 * I` of a fixing block of period `I` at `z`. -/
def blockStart (z : List (Fin 3)) (I : Nat) : Nat :=
  z.length + 1 - 2 * I

/-- Every position `pos ∈ [lo, hi)` of `ChainNoCF u lo hi` has a rooted fixing block of period `≥ 2`. -/
theorem chainNoCF_has_rooted_ge2 {u : List (Fin 3)} {lo hi pos : Nat} {P : Nat → Prop}
    (hch : ChainNoCF u lo hi) (hlo : lo ≤ pos) (hhi : pos < hi) (hP : P pos) :
    ∃ z c I, RootedInChain u lo hi P z c pos I := by
  rcases hch with ⟨husf, hulen, hnoCF⟩
  have hposW : pos < u.length := by omega
  have hsfTake : FinSquareFree (u.take pos) := finSquareFree_take pos husf
  -- Pick `a' ≠ u[pos]` such that `a' ≠ u[pos - 1]` if `pos ≥ 1`.
  have hexAlt : ∃ a' : Fin 3, a' ≠ u[pos]'hposW ∧
      (∀ (hp : 1 ≤ pos), a' ≠ u[pos - 1]'(by omega)) := by
    by_cases hp : 1 ≤ pos
    · refine ⟨A085794Cert.other3 (u[pos]'hposW) (u[pos - 1]'(by omega)),
              cert_other3_ne_left _ _, fun _ => cert_other3_ne_right _ _⟩
    · exact ⟨A085794Cert.other3 (u[pos]'hposW) (u[pos]'hposW),
              cert_other3_ne_left _ _, fun h1 => absurd h1 hp⟩
  rcases hexAlt with ⟨a', haNe, haPrev⟩
  have hnot13 : ¬ ExtendableBy (u.take pos ++ [a']) 13 := hnoCF pos ⟨hlo, hhi⟩ a' haNe
  have htakeLen : (u.take pos ++ [a']).length = pos + 1 := by
    simp [List.length_take_of_le (by omega : pos ≤ u.length)]
  by_cases hsf1 : FinSquareFree (u.take pos ++ [a'])
  · have h0 : ExtendableBy (u.take pos ++ [a']) 0 := hsf1
    rcases exists_maximal_extension_depth 13 (u.take pos ++ [a']) h0 hnot13 with ⟨d, hExtd, hNod1⟩
    have hd13 : d < 13 :=
      Classical.byContradiction fun hge => hnot13 (extendableBy_mono 13 d _ (by omega) hExtd)
    rcases extendableBy_witness d (u.take pos ++ [a']) hExtd with ⟨z, hzsf, hzlen, hzag⟩
    let lastZ := z[z.length - 1]'(by omega)
    let c := A085794Cert.other3 lastZ lastZ
    have hcne : c ≠ lastZ := cert_other3_ne_left _ _
    have hnotC : ¬ FinSquareFree (z ++ [c]) := by
      intro hsfc
      apply hNod1
      apply extendableBy_of_sf_extension (d + 1) (u.take pos ++ [a']) (z ++ [c]) hsfc (by simp; omega)
      intro j hj
      rw [List.getElem_append_left (by omega)]
      exact hzag j hj
    rcases exists_fixesLetter_of_not_sf hzsf hnotC with ⟨I, hfix⟩
    have hI2 : 2 ≤ I := by
      have hIp := hfix.2.1
      by_cases hI1 : I = 1
      · subst hI1
        exact absurd (fixesLetter_last_eq hfix).symm hcne
      · omega
    refine ⟨z, c, I, hlo, hhi, hP, hI2, hposW, by omega, by omega, ?_, ?_, hfix⟩
    · intro j hj
      have h1 := hzag j (by rw [htakeLen]; omega)
      rw [List.getElem_append_left (by simp [List.length_take_of_le (by omega : pos ≤ u.length)]; omega),
          List.getElem_take] at h1
      exact h1.symm
    · have h1 := hzag pos (by rw [htakeLen]; omega)
      rw [List.getElem_append_right (by simp [List.length_take_of_le (by omega : pos ≤ u.length)])] at h1
      simp only [List.length_take_of_le (by omega : pos ≤ u.length), Nat.sub_self, List.getElem_cons_zero] at h1
      rw [List.getElem_append_left (by omega)]
      exact fun heq => haNe (h1.symm.trans heq)
  · rcases exists_fixesLetter_of_not_sf hsfTake hsf1 with ⟨I, hfixI⟩
    have hI2 : 2 ≤ I := by
      have hIp := hfixI.2.1
      have h2I := hfixI.2.2.1
      by_cases hI1 : I = 1
      · subst hI1
        have hta : (u.take pos).length = pos := List.length_take_of_le (by omega)
        have hpos1 : 1 ≤ pos := by omega
        have hlast := fixesLetter_last_eq hfixI
        have hEq : (u.take pos)[(u.take pos).length - 1]'(by omega) = u[pos - 1]'(by omega) := by
          rw [List.getElem_take]; congr 1; omega
        rw [hEq] at hlast
        exact absurd hlast.symm (haPrev hpos1)
      · omega
    refine ⟨u.take pos, a', I, hlo, hhi, hP, hI2, hposW,
            by simp [List.length_take_of_le (by omega : pos ≤ u.length)],
            by simp [List.length_take_of_le (by omega : pos ≤ u.length)], ?_, ?_, hfixI⟩
    · intro j hj; simp [List.getElem_take]
    · rw [List.getElem_append_right (by simp [List.length_take_of_le (by omega : pos ≤ u.length)])]
      simp [List.length_take_of_le (by omega : pos ≤ u.length), haNe]

/-- **Existence of a Primitive Fixing Block (Paper III, Section 2, p. 45).** -/
theorem exists_primitive_in_chain {u : List (Fin 3)} {lo hi : Nat} {P : Nat → Prop}
    (hex : ∃ z c i I, RootedInChain u lo hi P z c i I) :
    ∃ z c i I, RootedInChain u lo hi P z c i I ∧
      ∀ z' c' i' I', RootedInChain u lo hi P z' c' i' I' →
        blockStart z I ≤ blockStart z' I' := by
  let Q (s : Nat) : Prop := ∃ z c i I, RootedInChain u lo hi P z c i I ∧ blockStart z I = s
  have hQex : ∃ s, Q s := by
    rcases hex with ⟨z, c, i, I, hr⟩
    exact ⟨blockStart z I, z, c, i, I, hr, rfl⟩
  have hMin : ∀ s, Q s → ∃ smin ≤ s, Q smin ∧ ∀ s', Q s' → smin ≤ s' := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro hQs
      by_cases hlt : ∃ s', s' < s ∧ Q s'
      · rcases hlt with ⟨s', hs'lt, hQs'⟩
        rcases ih s' hs'lt hQs' with ⟨smin, hle, hQmin, hmin⟩
        exact ⟨smin, by omega, hQmin, hmin⟩
      · refine ⟨s, Nat.le_refl _, hQs, fun s' hQs' => ?_⟩
        refine Classical.byContradiction fun hgt => hlt ⟨s', by omega, hQs'⟩
  rcases hQex with ⟨s0, hQ0⟩
  rcases hMin s0 hQ0 with ⟨smin, _, ⟨z, c, i, I, hr, hsEq⟩, hmin⟩
  refine ⟨z, c, i, I, hr, fun z' c' i' I' hr' => ?_⟩
  rw [hsEq]
  exact hmin (blockStart z' I') ⟨z', c', i', I', hr', rfl⟩

/-- **Primitive Block Non-Interference Lemma (Paper III, Section 3).** -/
theorem primitive_no_cf_at {u : List (Fin 3)} {lo hi : Nat} {P : Nat → Prop}
    (hch : ChainNoCF u lo hi)
    {zC : List (Fin 3)} {Ihat : Nat}
    (hprim : ∀ z' c' i' I', RootedInChain u lo hi P z' c' i' I' →
      blockStart zC Ihat ≤ blockStart z' I')
    {pref v : List (Fin 3)}
    (hprefLen : pref.length = blockStart zC Ihat)
    {pos : Nat} (hpos_ge : lo ≤ pos) (hpos_lt : pos < hi) (hPpos : P pos)
    (hposU : pos < u.length)
    (hv2 : 2 ≤ v.length)
    (hvLen : pref.length + v.length = pos + 1)
    (hagree : ∀ j (hj : j < pos), u[j]'(by omega) = (pref ++ v)[j]'(by simp; omega))
    (hdiff : (pref ++ v)[pos]'(by simp; omega) ≠ u[pos]'hposU)
    (hextV : ExtendableBy v 13) :
    False := by
  rcases hch with ⟨husf, hulen, hnoCF⟩
  let alt := (pref ++ v)[pos]'(by simp; omega)
  have hPV_eq : pref ++ v = u.take pos ++ [alt] := by
    apply List.ext_getElem
    · simp [List.length_take_of_le (by omega : pos ≤ u.length), hvLen]
    · intro j hj1 hj2
      by_cases hjp : j < pos
      · rw [List.getElem_append_left (as := u.take pos) (by rw [List.length_take_of_le (by omega)]; omega),
            List.getElem_take]
        exact (hagree j hjp).symm
      · have hjEq : j = pos := by simp at hj1; omega
        subst j
        rw [List.getElem_append_right (as := u.take pos) (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _)]
        simp only [List.length_take_of_le (by omega : pos ≤ u.length), Nat.sub_self, List.getElem_cons_zero]
        rfl
  have hnot13 : ¬ ExtendableBy (pref ++ v) 13 := by
    rw [hPV_eq]; exact hnoCF pos ⟨hpos_ge, hpos_lt⟩ alt hdiff
  have hInitEq : pref ++ v.take (v.length - 1) = u.take pos := by
    apply List.ext_getElem
    · simp [List.length_take_of_le (by omega : v.length - 1 ≤ v.length),
            List.length_take_of_le (by omega : pos ≤ u.length)]; omega
    · intro j hj1 hj2
      rw [List.getElem_take]
      have hjp : j < pos := by rw [List.length_take_of_le (by omega : pos ≤ u.length)] at hj2; exact hj2
      rw [hagree j hjp]
      have hsp : (pref ++ v.take (v.length - 1)) ++ v.drop (v.length - 1) = pref ++ v := by
        rw [List.append_assoc, List.take_append_drop]
      exact (getElem_append_left_eq hsp.symm _ hj1 rfl).symm
  have hsfInit : FinSquareFree (pref ++ v.take (v.length - 1)) := by
    rw [hInitEq]; exact finSquareFree_take pos husf
  rcases cf_prefix_forces_block (by omega) hsfInit hextV hnot13 with
    ⟨uS, cS, Istar, hfixS, huSge, huSle, h2Is, huSag⟩
  have hRootS : RootedInChain u lo hi P uS cS pos Istar := by
    refine ⟨hpos_ge, hpos_lt, hPpos, by omega, hposU, by omega, by omega, ?_, ?_, hfixS⟩
    · intro j hj
      have h1 := huSag j (by omega)
      rw [List.getElem_append_left (by omega)] at h1
      exact (hagree j hj).trans h1.symm
    · rw [huSag pos (by omega)]
      exact hdiff
  have hle := hprim _ _ _ _ hRootS
  rw [← hprefLen] at hle
  unfold blockStart at hle
  have h2I := hfixS.2.2.1
  omega

/-- **Primitive Block Non-Interference on Branch `zC` (Paper III, Section 3).** -/
theorem primitive_no_cf_on_branch {u : List (Fin 3)} {lo hi : Nat} {P : Nat → Prop}
    (hch : ChainNoCF u lo hi)
    {zC : List (Fin 3)} {cC : Fin 3} {kstar Ihat : Nat}
    (hrootC : RootedInChain u lo hi P zC cC kstar Ihat)
    (hprim : ∀ z' c' i' I', RootedInChain u lo hi P z' c' i' I' →
      blockStart zC Ihat ≤ blockStart z' I')
    {pref x2 : List (Fin 3)}
    (hprefLen : pref.length = blockStart zC Ihat)
    (hzEq : zC = pref ++ x2)
    {pos : Nat} (hpos1 : 1 ≤ pos) (hposLe : pos ≤ x2.length)
    (hgt : pref.length + pos > kstar)
    {alt : Fin 3}
    (hext : ExtendableBy (x2.take pos ++ [alt]) 13) :
    False := by
  rcases hrootC with ⟨hk_ge, hk_lt, hPk, _, hkU, hkZ, _, hzC_ag, hzC_diff, hfixC⟩
  rcases hch with ⟨_, _, hnoCF⟩
  have hzLen : zC.length = pref.length + x2.length := by rw [hzEq, List.length_append]
  let v := x2.take pos ++ [alt]
  have hvLen : v.length = pos + 1 := by simp [v, List.length_take_of_le hposLe]
  have hzC_k : zC[kstar]'(by omega) ≠ u[kstar]'hkU := by
    have hEq : (zC ++ [cC])[kstar]'(by simp; omega) = zC[kstar]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [← hEq]; exact hzC_diff
  have hsp : zC = (pref ++ x2.take pos) ++ x2.drop pos := by
    rw [List.append_assoc, List.take_append_drop, ← hzEq]
  have hPV_ag_k : ∀ j (hj : j < kstar + 1),
      (u.take kstar ++ [zC[kstar]'(by omega)])[j]'(by simp [List.length_take_of_le (by omega : kstar ≤ u.length)]; omega) =
      (pref ++ v)[j]'(by simp [hvLen]; omega) := by
    intro j hj
    have hPVsp : pref ++ v = (pref ++ x2.take pos) ++ [alt] := by rw [List.append_assoc]
    have hEqZ : (pref ++ v)[j]'(by simp [hvLen]; omega) = zC[j]'(by omega) := by
      have h1 := getElem_append_left_eq hPVsp (i := j) (j := j) (by simp [hvLen]; omega)
        (by simp [List.length_take_of_le hposLe]; omega) rfl
      have h2 := getElem_append_left_eq hsp (i := j) (j := j) (by omega)
        (by simp [List.length_take_of_le hposLe]; omega) rfl
      exact h1.trans h2.symm
    rw [hEqZ]
    by_cases hjk : j < kstar
    · rw [List.getElem_append_left (by simp [List.length_take_of_le (by omega : kstar ≤ u.length)]; omega),
          List.getElem_take, hzC_ag j hjk]
    · have hjEq : j = kstar := by omega
      subst j
      rw [List.getElem_append_right (by simp [List.length_take_of_le (by omega : kstar ≤ u.length)])]
      simp [List.length_take_of_le (by omega : kstar ≤ u.length)]
  have hnot13 : ¬ ExtendableBy (pref ++ v) 13 := by
    intro h13
    apply hnoCF kstar ⟨hk_ge, hk_lt⟩ (zC[kstar]'(by omega)) hzC_k
    rcases extendableBy_witness 13 (pref ++ v) h13 with ⟨uEnd, huSf, huLen, huAg⟩
    have hTakeLen : (u.take kstar ++ [zC[kstar]'(by omega)]).length = kstar + 1 := by
      simp [List.length_take_of_le (by omega : kstar ≤ u.length)]
    have hUge : kstar + 1 + 13 ≤ uEnd.length := by simp [hvLen] at huLen; omega
    apply extendableBy_of_sf_extension 13 (u.take kstar ++ [zC[kstar]'(by omega)]) (uEnd.take (kstar + 1 + 13))
      (finSquareFree_take (kstar + 1 + 13) huSf)
      (by rw [List.length_take_of_le hUge, hTakeLen])
    intro j hj
    rw [List.getElem_take]
    have hj1 : j < kstar + 1 := by rw [hTakeLen] at hj; exact hj
    rw [hPV_ag_k j hj1]
    exact huAg j (by simp [hvLen]; omega)
  have hInitEq : pref ++ v.take (v.length - 1) = pref ++ x2.take pos := by
    congr 1
    rw [hvLen, show pos + 1 - 1 = pos by omega]
    apply List.ext_getElem
    · simp [v, List.length_take_of_le hposLe]
    · intro j hj1 hj2
      rw [List.getElem_take, List.getElem_append_left (by simp [List.length_take_of_le hposLe] at hj2 ⊢; omega)]
  have hsfInit : FinSquareFree (pref ++ v.take (v.length - 1)) := by
    rw [hInitEq]
    exact finSquareFree_prefix (by rw [← hsp]; exact hfixC.1)
  rcases cf_prefix_forces_block (by omega) hsfInit hext hnot13 with
    ⟨uS, cS, Istar, hfixS, huSge, huSle, h2Is, huSag⟩
  have hUle13 : uS.length ≤ kstar + 13 := by
    refine Classical.byContradiction fun hgt13 => ?_
    apply hnoCF kstar ⟨hk_ge, hk_lt⟩ (zC[kstar]'(by omega)) hzC_k
    have hTakeLen : (u.take kstar ++ [zC[kstar]'(by omega)]).length = kstar + 1 := by
      simp [List.length_take_of_le (by omega : kstar ≤ u.length)]
    apply extendableBy_of_sf_extension 13 (u.take kstar ++ [zC[kstar]'(by omega)])
      (uS.take (kstar + 1 + 13))
      (finSquareFree_take (kstar + 1 + 13) hfixS.1)
      (by rw [List.length_take_of_le (by omega), hTakeLen])
    intro j hj
    rw [List.getElem_take]
    have hj1 : j < kstar + 1 := by rw [hTakeLen] at hj; exact hj
    have h1 := huSag j (by omega)
    rw [List.getElem_append_left (by omega)] at h1
    exact h1.trans (hPV_ag_k j hj1).symm
  have hRootS : RootedInChain u lo hi P uS cS kstar Istar := by
    refine ⟨hk_ge, hk_lt, hPk, by omega, hkU, by omega, hUle13, ?_, ?_, hfixS⟩
    · intro j hj
      have h1 := huSag j (by omega)
      rw [List.getElem_append_left (by omega)] at h1
      have h2 := hPV_ag_k j (by omega)
      rw [List.getElem_append_left (by simp [List.length_take_of_le (by omega : kstar ≤ u.length)]; omega),
          List.getElem_take] at h2
      exact h2.trans h1.symm
    · rw [huSag kstar (by omega)]
      have h2 := hPV_ag_k kstar (by omega)
      rw [List.getElem_append_right (by simp [List.length_take_of_le (by omega : kstar ≤ u.length)])] at h2
      simp only [List.length_take_of_le (by omega : kstar ≤ u.length), Nat.sub_self, List.getElem_cons_zero] at h2
      exact fun heq => hzC_k (h2.trans heq)
  have hle := hprim _ _ _ _ hRootS
  rw [← hprefLen] at hle
  unfold blockStart at hle
  have h2I := hfixS.2.2.1
  omega

/-- Every prefix `u ++ f.take (t + 1)` of a `ForcedToCF u f` path is 13-extendable. -/
theorem extendableBy_prefix_of_forced {u f : List (Fin 3)}
    (hfc : ForcedToCF u f) {t : Nat} (ht : t < f.length) :
    ExtendableBy (u ++ f.take (t + 1)) 13 := by
  rcases hfc with ⟨_, _, b1, _, _, he1, _⟩
  rcases extendableBy_witness 13 _ he1 with ⟨wE, hwSf, hwLen, hwAg⟩
  have hLenT : (u ++ f.take (t + 1)).length = u.length + (t + 1) := by
    simp [List.length_take_of_le (by omega : t + 1 ≤ f.length)]
  have hLe : (u ++ f.take (t + 1)).length + 13 ≤ wE.length := by
    simp at hwLen; omega
  apply extendableBy_of_sf_extension 13 (u ++ f.take (t + 1)) (wE.take ((u ++ f.take (t + 1)).length + 13))
    (finSquareFree_take _ hwSf)
    (by rw [List.length_take_of_le hLe])
  intro j hj
  rw [List.getElem_take, hwAg j (by simp; omega)]
  by_cases hju : j < u.length
  · rw [List.getElem_append_left hju, List.getElem_append_left (by simp; omega), List.getElem_append_left hju]
  · rw [List.getElem_append_left (as := u ++ f) (by simp [hLenT] at hj ⊢; omega),
        List.getElem_append_right (as := u) (by omega),
        List.getElem_append_right (as := u) (by omega),
        List.getElem_take]

/-- Either `u` agrees with `f` on `[base, base + f.length)` or there is a first mismatch `t < f.length`. -/
theorem follow_or_first_mismatch {u f : List (Fin 3)} {base : Nat}
    (hlen : base + f.length ≤ u.length) :
    (∀ t (ht : t < f.length), u[base + t]'(by omega) = f[t]'ht) ∨
    (∃ t, ∃ (ht : t < f.length),
      (∀ s (hs : s < t), u[base + s]'(by omega) = f[s]'(by omega)) ∧
      u[base + t]'(by omega) ≠ f[t]'ht) := by
  by_cases hall : ∀ t (ht : t < f.length), u[base + t]'(by omega) = f[t]'ht
  · exact Or.inl hall
  · right
    have hex : ∃ t, ∃ ht : t < f.length, u[base + t]'(by omega) ≠ f[t]'ht :=
      Classical.byContradiction fun hno => hall fun t ht =>
        Classical.byContradiction fun hne => hno ⟨t, ht, hne⟩
    have hMin : ∀ t, (∃ ht : t < f.length, u[base + t]'(by omega) ≠ f[t]'ht) →
        ∃ t0 ≤ t, ∃ ht0 : t0 < f.length,
          (∀ s (hs : s < t0), u[base + s]'(by omega) = f[s]'(by omega)) ∧
          u[base + t0]'(by omega) ≠ f[t0]'ht0 := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ⟨ht, hne⟩
        by_cases hprev : ∃ s, s < t ∧ ∃ hs : s < f.length, u[base + s]'(by omega) ≠ f[s]'hs
        · rcases hprev with ⟨s, hst, hs, hneS⟩
          rcases ih s hst ⟨hs, hneS⟩ with ⟨t0, hle, ht0, hag, hne0⟩
          exact ⟨t0, by omega, ht0, hag, hne0⟩
        · refine ⟨t, Nat.le_refl _, ht, fun s hs => ?_, hne⟩
          exact Classical.byContradiction fun hneS => hprev ⟨s, hs, by omega, hneS⟩
    rcases hex with ⟨t, ht, hne⟩
    rcases hMin t ⟨ht, hne⟩ with ⟨t0, _, ht0, hag, hne0⟩
    exact ⟨t0, ht0, hag, hne0⟩

/-- If `u` is square-free and agrees with `pref ++ v` on `< pref.length + v.length`, and `u.length ≥ pref.length + v.length + d`,
    then `v` is `d`-extendable. -/
theorem extendableBy_suffix_of_word {u pref v : List (Fin 3)} {d : Nat}
    (hsfU : FinSquareFree u)
    (hlenU : pref.length + v.length + d ≤ u.length)
    (hag : ∀ j (hj : j < v.length), u[pref.length + j]'(by omega) = v[j]'hj) :
    ExtendableBy v d := by
  let ext := (u.drop pref.length).take (v.length + d)
  have hsfExt : FinSquareFree ext := finSquareFree_take _ (finSquareFree_drop pref.length hsfU)
  apply extendableBy_of_sf_extension d v ext hsfExt
    (by simp [ext, List.length_take_of_le (by simp [List.length_drop]; omega : v.length + d ≤ (u.drop pref.length).length)])
  intro j hj
  simp only [ext, List.getElem_take, List.getElem_drop]
  exact hag j hj

/-- Pigeonhole on `Fin 3`: if `b1 ≠ b2`, both are `≠ prev`, and `c ≠ prev`, then `c = b1 ∨ c = b2`. -/
theorem fin3_eq_or_of_ne {prev b1 b2 c : Fin 3}
    (h12 : b1 ≠ b2) (h1 : b1 ≠ prev) (h2 : b2 ≠ prev) (hc : c ≠ prev) :
    c = b1 ∨ c = b2 := by
  revert prev b1 b2 c h12 h1 h2 hc; decide

private theorem paperIIIFBProp_subst {x : List (Fin 3)} {N : Nat} (hx : x.length = N)
    (h : PaperIIIFBProp x) :
    let x2 := x ++ x.take (N - 1)
    ∃ (k1 : Nat) (altK1 : Fin 3) (j1 : Nat) (f2 : List (Fin 3)),
      1 ≤ k1 ∧ k1 ≤ 2 * N - 1 ∧ (2 * N - 1) - k1 ≤ 5 ∧
      (∀ (h : k1 < x2.length), altK1 ≠ x2[k1]'h) ∧
      (k1 = 2 * N - 1 → ∀ (h : N - 1 < x.length), altK1 ≠ x[N - 1]'h) ∧
      ExtendableBy (x2.take k1 ++ [altK1]) 13 ∧
      (1 ≤ j1 ∧ j1 < k1 ∧ (2 * N - 1) - j1 ≤ 11 ∧
        ∃ (altJ1 : Fin 3) (hj1 : j1 < x2.length),
          altJ1 ≠ x2[j1]'hj1 ∧ ExtendableBy (x2.take j1 ++ [altJ1]) 13) ∧
      (∀ p, k1 < p → p ≤ 2 * N - 1 →
        ∀ (alt : Fin 3) (hp1 : p - 1 < x2.length),
          alt ≠ x2[p - 1]'hp1 →
          (∀ (h : p < x2.length), alt ≠ x2[p]'h) →
          (p = 2 * N - 1 → ∀ (h : N - 1 < x.length), alt ≠ x[N - 1]'h) →
          FinSquareFree (x2.take p ++ [alt]) →
          p - j1 ≤ 9 ∧ ¬ ExtendableBy (x2.take p ++ [alt]) 3) ∧
      k1 + 1 + f2.length - j1 - 1 ≤ 11 ∧
      (N ≤ 35 → k1 + 1 + f2.length - j1 - 1 ≤ 8 ∧ (2 * N - 1) - j1 ≤ 8) ∧
      (2 * N - ((2 * N - 1) - k1) ≤ 41 → k1 + 1 + f2.length - j1 - 1 ≤ 7) ∧
      ForcedToCF (x2.take k1 ++ [altK1]) f2 ∧
      (2 * N - ((2 * N - 1) - k1) < 66 →
        ∀ b : Fin 3, ExtendableBy (x2.take k1 ++ [altK1] ++ f2 ++ [b]) 13 →
          ∃ f3 : List (Fin 3),
            (k1 + 1 + f2.length) + 1 + f3.length - j1 - 1 ≤ 12 ∧
            ForcedToCF (x2.take k1 ++ [altK1] ++ f2 ++ [b]) f3) ∧
      (2 * N - ((2 * N - 1) - j1) < 66 → k1 + 1 + f2.length > 12 →
        ∃ (j0 : Nat) (altJ0 : Fin 3) (hj0 : j0 < x2.length),
          1 ≤ j0 ∧ j0 < j1 ∧ (k1 + 1 + f2.length) - j0 - 1 ≤ 12 ∧
          altJ0 ≠ x2[j0]'hj0 ∧ ExtendableBy (x2.take j0 ++ [altJ0]) 13) := by
  subst hx; exact h

private theorem paperIIIFBProp40_subst {x : List (Fin 3)} {N : Nat} (hx : x.length = N)
    (h : PaperIIIFBProp40 x) :
    let x2 := x ++ x.take (N - 1)
    ∃ (k1 : Nat) (altK1 : Fin 3),
      1 ≤ k1 ∧ k1 ≤ 2 * N - 1 ∧ (2 * N - 1) - k1 ≤ 5 ∧
      (∀ (h : k1 < x2.length), altK1 ≠ x2[k1]'h) ∧
      (k1 = 2 * N - 1 → ∀ (h : N - 1 < x.length), altK1 ≠ x[N - 1]'h) ∧
      ExtendableBy (x2.take k1 ++ [altK1]) 13 := by
  subst hx; exact h

private theorem finSquareFree_adj_ne {v : List (Fin 3)} (hsf : FinSquareFree v)
    {i : Nat} (hi : i + 1 < v.length) :
    v[i + 1]'hi ≠ v[i]'(by omega) := by
  rcases hsf i 1 (by omega) (by omega) with ⟨k, hk, hne⟩
  have hk0 : k = 0 := by omega
  subst hk0
  exact fun e => hne (by simpa using e.symm)

private theorem agree_pref_take_alt {u zC pref x2 : List (Fin 3)} {alt : Fin 3} {kstar k1 : Nat}
    (hzEq : zC = pref ++ x2) (hk1_le : k1 ≤ x2.length)
    (hkU : kstar < u.length) (hkZ : kstar ≤ zC.length)
    (hk1_eq : pref.length + k1 = kstar)
    (hzC_ag : ∀ j (hj : j < kstar), u[j]'(by omega) = zC[j]'(by omega))
    (hu_at : u[kstar]'hkU = alt) :
    ∀ j (hj : j < kstar + 1),
      u[j]'(by omega) =
      (pref ++ (x2.take k1 ++ [alt]))[j]'(by simp [List.length_take_of_le hk1_le]; omega) := by
  have htakeLen : (x2.take k1).length = k1 := List.length_take_of_le hk1_le
  have hvLen : (x2.take k1 ++ [alt]).length = k1 + 1 := by simp [htakeLen]
  have hsp : zC = (pref ++ x2.take k1) ++ x2.drop k1 := by
    rw [List.append_assoc, List.take_append_drop, ← hzEq]
  have hPVsp : pref ++ (x2.take k1 ++ [alt]) = (pref ++ x2.take k1) ++ [alt] :=
    (List.append_assoc _ _ _).symm
  intro j hj
  by_cases hjk : j < kstar
  · rw [hzC_ag j hjk]
    have h1 := getElem_append_left_eq hsp (i := j) (j := j) (by omega) (by simp [htakeLen]; omega) rfl
    have h2 := getElem_append_left_eq hPVsp (i := j) (j := j) (by simp [hvLen]; omega) (by simp [htakeLen]; omega) rfl
    exact h1.trans h2.symm
  · have hjEq : j = kstar := by omega
    subst j
    have h2 := getElem_append_right_eq hPVsp (i := kstar) (j := 0)
      (by simp [hvLen]; omega) (by simp) (by simp [htakeLen]; omega)
    exact hu_at.trans h2.symm

private theorem singleton_extendableBy_13 (a : Fin 3) : ExtendableBy [a] 13 := by
  match a with
  | ⟨0, _⟩ =>
    exact cert_extendableBy_of_sf_append
      [1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1] [0] (by decide)
  | ⟨1, _⟩ =>
    exact cert_extendableBy_of_sf_append
      [2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2] [1] (by decide)
  | ⟨2, _⟩ =>
    exact cert_extendableBy_of_sf_append
      [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0] [2] (by decide)

private theorem primitive_start_lt_lo {u : List (Fin 3)} {lo hi : Nat} {P : Nat → Prop}
    (hch : ChainNoCF u lo hi)
    {zC pref x2 : List (Fin 3)} {kstar Ihat : Nat}
    (hprim : ∀ z' c' i' I', RootedInChain u lo hi P z' c' i' I' →
      blockStart zC Ihat ≤ blockStart z' I')
    (hprefLen : pref.length = blockStart zC Ihat)
    (hzEq : zC = pref ++ x2)
    (hkU : kstar < u.length) (hkZ : kstar ≤ zC.length)
    (hzC_ag : ∀ j (hj : j < kstar), u[j]'(by omega) = zC[j]'(by omega))
    (hltK : pref.length < kstar) (hhi : pref.length < hi)
    (hP : lo ≤ pref.length → P pref.length) :
    pref.length < lo := by
  refine Classical.byContradiction fun hge => ?_
  have hlo : lo ≤ pref.length := by omega
  let pos := pref.length
  have hposU : pos < u.length := by omega
  have hexAlt : ∃ alt : Fin 3, alt ≠ u[pos]'hposU ∧ (∀ (hp : 1 ≤ pos), alt ≠ u[pos - 1]'(by omega)) := by
    by_cases hp : 1 ≤ pos
    · exact ⟨A085794Cert.other3 (u[pos]'hposU) (u[pos - 1]'(by omega)),
        cert_other3_ne_left _ _, fun _ => cert_other3_ne_right _ _⟩
    · exact ⟨A085794Cert.other3 (u[pos]'hposU) (u[pos]'hposU),
        cert_other3_ne_left _ _, fun h1 => absurd h1 hp⟩
  rcases hexAlt with ⟨alt, haltNe, haltPrev⟩
  have hprefEq : pref = u.take pos := by
    apply List.ext_getElem
    · simp [pos, List.length_take_of_le (by omega : pos ≤ u.length)]
    · intro j hj1 hj2
      rw [List.getElem_take, hzC_ag j (by omega)]
      exact (getElem_append_left_eq hzEq (i := j) (j := j) (by omega) hj1 rfl).symm
  have hnot13 : ¬ ExtendableBy (pref ++ [alt]) 13 := by
    rw [hprefEq]
    exact hch.2.2 pos ⟨hlo, hhi⟩ alt haltNe
  have hsfInit : FinSquareFree (pref ++ ([alt] : List (Fin 3)).take (([alt] : List (Fin 3)).length - 1)) := by
    simp only [List.length_singleton, Nat.sub_self, List.take_zero, List.append_nil, hprefEq]
    exact finSquareFree_take pos hch.1
  rcases cf_prefix_forces_block (v := [alt]) (by simp) hsfInit (singleton_extendableBy_13 alt) hnot13 with
    ⟨uS, cS, Istar, hfixS, huSge, huSle, h2Is, huSag⟩
  have hIstar2 : 2 ≤ Istar := by
    have hIp := hfixS.2.1
    have h2I := hfixS.2.2.1
    by_cases h1 : Istar = 1
    · subst h1
      have huSlen : uS.length = pos := by simp at huSge h2Is; omega
      have hpos1 : 1 ≤ pos := by omega
      have hcS : cS = alt := by
        have hEq := huSag pos (by simp [pos])
        have hL := getElem_append_singleton_last rfl (a := uS) (x := cS) (i := pos) (by simp; omega) (by omega)
        have hR := getElem_append_singleton_last rfl (a := pref) (x := alt) (i := pos) (by simp [pos]) rfl
        rw [hL, hR] at hEq; exact hEq
      have hlast := fixesLetter_last_eq hfixS
      have hEq1 := huSag (pos - 1) (by simp [pos]; omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hEq1
      have hEq2 : pref[pos - 1]'(by omega) = u[pos - 1]'(by omega) := by
        have := getElem_eq_of_eq hprefEq (i := pos - 1) (j := pos - 1) (by omega)
          (by simp [List.length_take_of_le (by omega : pos ≤ u.length)]; omega) rfl
        rw [List.getElem_take] at this; exact this
      have hEq3 : uS[uS.length - 1]'(by omega) = uS[pos - 1]'(by omega) :=
        getElem_eq_of_eq rfl _ _ (by omega)
      have hcontr : u[pos - 1]'(by omega) = alt :=
        hEq2.symm.trans (hEq1.symm.trans (hEq3.symm.trans (hlast.trans hcS)))
      exact absurd hcontr.symm (haltPrev hpos1)
    · omega
  have hRootS : RootedInChain u lo hi P uS cS pos Istar := by
    refine ⟨hlo, hhi, hP hlo, hIstar2, hposU, by simp at huSge; omega, by simp at huSle; omega, ?_, ?_, hfixS⟩
    · intro j hj
      have h1 := huSag j (by simp; omega)
      rw [List.getElem_append_left (by simp at huSge; omega), List.getElem_append_left (by omega)] at h1
      have h2 := getElem_eq_of_eq hprefEq (i := j) (j := j) (by omega)
        (by simp [List.length_take_of_le (by omega : pos ≤ u.length)]; omega) rfl
      rw [List.getElem_take] at h2
      exact h2.symm.trans h1.symm
    · have h1 := huSag pos (by simp [pos])
      have hR := getElem_append_singleton_last rfl (a := pref) (x := alt) (i := pos) (by simp [pos]) rfl
      rw [h1, hR]; exact haltNe
  have hle := hprim _ _ _ _ hRootS
  rw [← hprefLen] at hle
  unfold blockStart at hle
  have h2I := hfixS.2.2.1
  omega

private theorem primitive_no_cf_on_x2 {u : List (Fin 3)} {lo hi : Nat} {P : Nat → Prop}
    (hch : ChainNoCF u lo hi)
    {zC pref x2 : List (Fin 3)} {kstar Ihat pos : Nat} {alt : Fin 3}
    (hprim : ∀ z' c' i' I', RootedInChain u lo hi P z' c' i' I' →
      blockStart zC Ihat ≤ blockStart z' I')
    (hprefLen : pref.length = blockStart zC Ihat)
    (hzEq : zC = pref ++ x2)
    (hkU : kstar < u.length) (hkZ : kstar ≤ zC.length)
    (hzC_ag : ∀ j (hj : j < kstar), u[j]'(by omega) = zC[j]'(by omega))
    (hpos1 : 1 ≤ pos) (hposX2 : pos < x2.length)
    (hlo : lo ≤ pref.length + pos) (hhi : pref.length + pos < hi)
    (hltK : pref.length + pos < kstar) (hP : P (pref.length + pos))
    (haltNe : alt ≠ x2[pos]'hposX2)
    (hext : ExtendableBy (x2.take pos ++ [alt]) 13) :
    False := by
  have htakeLen : (x2.take pos).length = pos := List.length_take_of_le (by omega)
  have hvLen : (x2.take pos ++ [alt]).length = pos + 1 := by simp [htakeLen]
  have hsp : zC = (pref ++ x2.take pos) ++ x2.drop pos := by
    rw [List.append_assoc, List.take_append_drop, ← hzEq]
  have hPVsp : pref ++ (x2.take pos ++ [alt]) = (pref ++ x2.take pos) ++ [alt] :=
    (List.append_assoc _ _ _).symm
  apply primitive_no_cf_at (v := x2.take pos ++ [alt]) hch hprim hprefLen hlo hhi hP (by omega) (by omega) (by omega)
  · intro j hj
    rw [hzC_ag j (by omega)]
    have h1 := getElem_append_left_eq hsp (i := j) (j := j) (by omega) (by simp [htakeLen]; omega) rfl
    have h2 := getElem_append_left_eq hPVsp (i := j) (j := j) (by simp [hvLen]; omega) (by simp [htakeLen]; omega) rfl
    exact h1.trans h2.symm
  · have hL : (pref ++ (x2.take pos ++ [alt]))[pref.length + pos]'(by simp [hvLen]) = alt :=
      getElem_append_singleton_last hPVsp (by simp [hvLen]) (by simp [htakeLen])
    rw [hL, hzC_ag (pref.length + pos) hltK, getElem_append_right_eq hzEq _ hposX2 rfl]
    exact haltNe
  · exact hext

private theorem branch_letter_eq_altK1 {u zC pref x : List (Fin 3)} {cC altK1 : Fin 3}
    {kstar N k1 : Nat}
    (hsfU : FinSquareFree u) (hN2 : 2 ≤ N) (hxlen : x.length = N)
    (hzEq : zC = pref ++ (x ++ x.take (N - 1)))
    (hsfX2 : FinSquareFree (x ++ x.take (N - 1)))
    (hlast : x[N - 1]'(by omega) = cC)
    (hkU : kstar < u.length) (hkZ : kstar ≤ zC.length)
    (hzC_ag : ∀ j (hj : j < kstar), u[j]'(by omega) = zC[j]'(by omega))
    (hzC_diff : (zC ++ [cC])[kstar]'(by simp; omega) ≠ u[kstar]'hkU)
    (hk1_1 : 1 ≤ k1) (hk1_2 : k1 ≤ 2 * N - 1) (hk1_eq : pref.length + k1 = kstar)
    (haltK1_lt : ∀ (h : k1 < (x ++ x.take (N - 1)).length), altK1 ≠ (x ++ x.take (N - 1))[k1]'h)
    (haltK1_eq : k1 = 2 * N - 1 → ∀ (h : N - 1 < x.length), altK1 ≠ x[N - 1]'h)
    (hextK1 : ExtendableBy ((x ++ x.take (N - 1)).take k1 ++ [altK1]) 13) :
    u[kstar]'hkU = altK1 := by
  have hlenX2 : (x ++ x.take (N - 1)).length = 2 * N - 1 := by
    simp only [List.length_append, List.length_take_of_le (by omega : N - 1 ≤ x.length), hxlen]; omega
  have hzLen : zC.length = pref.length + (2 * N - 1) := by rw [hzEq, List.length_append, hlenX2]
  have hprev_eq : u[kstar - 1]'(by omega) = (x ++ x.take (N - 1))[k1 - 1]'(by omega) := by
    rw [hzC_ag (kstar - 1) (by omega)]
    exact getElem_append_right_eq hzEq _ (by omega) (by omega)
  have hu_ne_prev : u[kstar]'hkU ≠ (x ++ x.take (N - 1))[k1 - 1]'(by omega) := by
    rw [← hprev_eq]
    have h1 := finSquareFree_adj_ne hsfU (i := kstar - 1) (by omega)
    exact fun e => h1 ((getElem_eq_of_eq rfl _ _ (by omega)).trans e)
  have halt_ne_prev : altK1 ≠ (x ++ x.take (N - 1))[k1 - 1]'(by omega) := by
    have hsfK1 := extendableBy_zero_of 13 _ hextK1
    have htakeLen : ((x ++ x.take (N - 1)).take k1).length = k1 := List.length_take_of_le (by omega)
    have h1 := finSquareFree_adj_ne hsfK1 (i := k1 - 1) (by simp [htakeLen]; omega)
    have hL : ((x ++ x.take (N - 1)).take k1 ++ [altK1])[k1 - 1 + 1]'(by simp [htakeLen]; omega) = altK1 :=
      getElem_append_singleton_last rfl (by simp [htakeLen]; omega) (by omega)
    have hR : ((x ++ x.take (N - 1)).take k1 ++ [altK1])[k1 - 1]'(by simp [htakeLen]; omega) =
              (x ++ x.take (N - 1))[k1 - 1]'(by omega) := by
      rw [List.getElem_append_left (by simp [htakeLen]; omega), List.getElem_take]
    rw [hL, hR] at h1
    exact h1
  have hforb_ne : (zC ++ [cC])[kstar]'(by simp; omega) ≠ altK1 := by
    by_cases hend : k1 = 2 * N - 1
    · have hL : (zC ++ [cC])[kstar]'(by simp; omega) = cC :=
        getElem_append_singleton_last rfl (by simp; omega) (by omega)
      rw [hL, ← hlast]
      exact fun e => haltK1_eq hend (by omega) e.symm
    · rw [List.getElem_append_left (by omega), getElem_append_right_eq hzEq (j := k1) _ (by omega) (by omega)]
      exact fun e => haltK1_lt (by omega) e.symm
  have hforb_ne_prev : (zC ++ [cC])[kstar]'(by simp; omega) ≠ (x ++ x.take (N - 1))[k1 - 1]'(by omega) := by
    by_cases hend : k1 = 2 * N - 1
    · have hL : (zC ++ [cC])[kstar]'(by simp; omega) = x[N - 1]'(by omega) :=
        (getElem_append_singleton_last rfl (by simp; omega) (by omega)).trans hlast.symm
      have hR : (x ++ x.take (N - 1))[k1 - 1]'(by omega) = x[N - 2]'(by omega) := by
        rw [List.getElem_append_right (by omega), List.getElem_take]
        congr 1; omega
      rw [hL, hR]
      have h1 := finSquareFree_adj_ne (finSquareFree_prefix hsfX2) (i := N - 2) (by omega)
      exact fun e => h1 ((getElem_eq_of_eq rfl _ _ (by omega)).trans e)
    · rw [List.getElem_append_left (by omega), getElem_append_right_eq hzEq (j := k1) _ (by omega) (by omega)]
      have h1 := finSquareFree_adj_ne hsfX2 (i := k1 - 1) (by omega)
      exact fun e => h1 ((getElem_eq_of_eq rfl _ _ (by omega)).trans e)
  rcases fin3_eq_or_of_ne hforb_ne hforb_ne_prev halt_ne_prev hu_ne_prev with heq | heq
  · exact absurd heq.symm hzC_diff
  · exact heq

private theorem branch_above_k1_impossible {u zC pref x : List (Fin 3)} {cC : Fin 3}
    {kstar N k1 j1 : Nat}
    (hsfU : FinSquareFree u) (hN2 : 2 ≤ N) (hxlen : x.length = N)
    (hzEq : zC = pref ++ (x ++ x.take (N - 1)))
    (hlast : x[N - 1]'(by omega) = cC)
    (hkU : kstar < u.length) (hkZ : kstar ≤ zC.length)
    (hzC_ag : ∀ j (hj : j < kstar), u[j]'(by omega) = zC[j]'(by omega))
    (hzC_diff : (zC ++ [cC])[kstar]'(by simp; omega) ≠ u[kstar]'hkU)
    (hk1_1 : 1 ≤ k1) (hk1_lt : pref.length + k1 < kstar)
    (hlenU : kstar - pref.length - j1 ≤ 9 → kstar + 4 ≤ u.length)
    (hAbove : ∀ p, k1 < p → p ≤ 2 * N - 1 →
      ∀ (alt : Fin 3) (hp1 : p - 1 < (x ++ x.take (N - 1)).length),
        alt ≠ (x ++ x.take (N - 1))[p - 1]'hp1 →
        (∀ (h : p < (x ++ x.take (N - 1)).length), alt ≠ (x ++ x.take (N - 1))[p]'h) →
        (p = 2 * N - 1 → ∀ (h : N - 1 < x.length), alt ≠ x[N - 1]'h) →
        FinSquareFree ((x ++ x.take (N - 1)).take p ++ [alt]) →
        p - j1 ≤ 9 ∧ ¬ ExtendableBy ((x ++ x.take (N - 1)).take p ++ [alt]) 3) :
    False := by
  have hlenX2 : (x ++ x.take (N - 1)).length = 2 * N - 1 := by
    simp only [List.length_append, List.length_take_of_le (by omega : N - 1 ≤ x.length), hxlen]; omega
  have hzLen : zC.length = pref.length + (2 * N - 1) := by rw [hzEq, List.length_append, hlenX2]
  let p := kstar - pref.length
  have hp_gt : k1 < p := by omega
  have hp_le : p ≤ 2 * N - 1 := by omega
  have htakeLen : ((x ++ x.take (N - 1)).take p).length = p := List.length_take_of_le (by omega)
  have hvLen : ((x ++ x.take (N - 1)).take p ++ [u[kstar]'hkU]).length = p + 1 := by simp [htakeLen]
  have hagP : ∀ j (hj : j < ((x ++ x.take (N - 1)).take p ++ [u[kstar]'hkU]).length),
      u[pref.length + j]'(by omega) = ((x ++ x.take (N - 1)).take p ++ [u[kstar]'hkU])[j]'hj := by
    intro j hj
    by_cases hjp : j < p
    · rw [List.getElem_append_left (by omega), List.getElem_take, hzC_ag (pref.length + j) (by omega)]
      exact getElem_append_right_eq hzEq _ (by omega) rfl
    · have hjEq : j = p := by omega
      subst j
      have hR := getElem_append_singleton_last rfl (a := (x ++ x.take (N - 1)).take p) (x := u[kstar]'hkU)
        hj (by omega)
      exact (getElem_eq_of_eq rfl _ _ (by omega)).trans hR.symm
  have hsfAlt : FinSquareFree ((x ++ x.take (N - 1)).take p ++ [u[kstar]'hkU]) :=
    extendableBy_zero_of 0 _ (extendableBy_suffix_of_word hsfU (by omega) hagP)
  have hnePrev : u[kstar]'hkU ≠ (x ++ x.take (N - 1))[p - 1]'(by omega) := by
    have hprev : u[kstar - 1]'(by omega) = (x ++ x.take (N - 1))[p - 1]'(by omega) := by
      rw [hzC_ag (kstar - 1) (by omega)]
      exact getElem_append_right_eq hzEq _ (by omega) (by omega)
    rw [← hprev]
    have h1 := finSquareFree_adj_ne hsfU (i := kstar - 1) (by omega)
    exact fun e => h1 ((getElem_eq_of_eq rfl _ _ (by omega)).trans e)
  have hneAt : ∀ (h : p < (x ++ x.take (N - 1)).length), u[kstar]'hkU ≠ (x ++ x.take (N - 1))[p]'h := by
    intro h
    have hEqZ : (zC ++ [cC])[kstar]'(by simp; omega) = (x ++ x.take (N - 1))[p]'h := by
      rw [List.getElem_append_left (by omega)]
      exact getElem_append_right_eq hzEq _ h (by omega)
    rw [← hEqZ]; exact fun e => hzC_diff e.symm
  have hneEnd : p = 2 * N - 1 → ∀ (h : N - 1 < x.length), u[kstar]'hkU ≠ x[N - 1]'h := by
    intro hend _
    have hEqZ : (zC ++ [cC])[kstar]'(by simp; omega) = cC :=
      getElem_append_singleton_last rfl (by simp; omega) (by omega)
    rw [hlast, ← hEqZ]; exact fun e => hzC_diff e.symm
  rcases hAbove p hp_gt hp_le (u[kstar]'hkU) (by omega) hnePrev hneAt hneEnd hsfAlt with ⟨hp_j1, hNot3⟩
  apply hNot3
  have hu4 : kstar + 4 ≤ u.length := hlenU hp_j1
  exact extendableBy_suffix_of_word hsfU (by omega) hagP

private theorem primitive_no_cf_forced {u : List (Fin 3)} {lo hi : Nat} {P : Nat → Prop}
    (hch : ChainNoCF u lo hi)
    {zC pref v0 f : List (Fin 3)} {Ihat base : Nat}
    (hprim : ∀ z' c' i' I', RootedInChain u lo hi P z' c' i' I' →
      blockStart zC Ihat ≤ blockStart z' I')
    (hprefLen : pref.length = blockStart zC Ihat)
    (hv0 : 1 ≤ v0.length)
    (hbase : pref.length + v0.length = base)
    (hlo : lo ≤ base) (hhi : base + f.length < hi)
    (hP : ∀ pos, base ≤ pos → pos ≤ base + f.length → P pos)
    (hag : ∀ j (hj : j < base), u[j]'(by rcases hch with ⟨_, hulen, _⟩; omega) = (pref ++ v0)[j]'(by simp; omega))
    (hfc : ForcedToCF v0 f) :
    False := by
  have huLen : hi ≤ u.length := by rcases hch with ⟨_, h, _⟩; exact h
  rcases follow_or_first_mismatch (u := u) (f := f) (base := base) (by omega) with hall | ⟨t, ht, hagT, hneT⟩
  · rcases hfc with ⟨_, _, b1, b2, hb12, heb1, heb2⟩
    have hposU : base + f.length < u.length := by omega
    have hChoose : ∃ bAlt : Fin 3, bAlt ≠ u[base + f.length]'hposU ∧ ExtendableBy (v0 ++ f ++ [bAlt]) 13 := by
      by_cases h1 : b1 = u[base + f.length]'hposU
      · exact ⟨b2, fun e => hb12 (h1.trans e.symm), heb2⟩
      · exact ⟨b1, h1, heb1⟩
    rcases hChoose with ⟨bAlt, hbNe, hbExt⟩
    have hsp1 : pref ++ (v0 ++ f ++ [bAlt]) = (pref ++ v0 ++ f) ++ [bAlt] := by
      simp only [List.append_assoc]
    have hsp2 : pref ++ v0 ++ f = (pref ++ v0) ++ f := rfl
    apply primitive_no_cf_at (v := v0 ++ f ++ [bAlt]) hch hprim hprefLen (by omega) hhi
      (hP _ (by omega) (Nat.le_refl _)) hposU (by simp; omega) (by simp; omega)
    · intro j hj
      have hL := getElem_append_left_eq hsp1 (i := j) (j := j) (by simp; omega) (by simp; omega) rfl
      rw [hL]
      by_cases hjb : j < base
      · rw [hag j hjb]
        exact (getElem_append_left_eq hsp2 (i := j) (j := j) (by simp; omega) (by simp; omega) rfl).symm
      · have hR := getElem_append_right_eq hsp2 (i := j) (j := j - base) (by simp; omega) (by omega) (by simp; omega)
        rw [hR]
        exact (getElem_eq_of_eq rfl _ _ (by omega)).trans (hall (j - base) (by omega))
    · have hL := getElem_append_singleton_last hsp1 (i := base + f.length) (by simp; omega) (by simp; omega)
      rw [hL]; exact hbNe
    · exact hbExt
  · have hextT := extendableBy_prefix_of_forced hfc ht
    have hposU : base + t < u.length := by omega
    have htakeLen : (f.take (t + 1)).length = t + 1 := List.length_take_of_le (by omega)
    have hsp : pref ++ (v0 ++ f.take (t + 1)) = (pref ++ v0) ++ f.take (t + 1) :=
      (List.append_assoc _ _ _).symm
    apply primitive_no_cf_at (v := v0 ++ f.take (t + 1)) hch hprim hprefLen (by omega) (by omega)
      (hP _ (by omega) (by omega)) hposU (by simp [htakeLen]; omega) (by simp [htakeLen]; omega)
    · intro j hj
      by_cases hjb : j < base
      · rw [hag j hjb]
        exact (getElem_append_left_eq hsp (i := j) (j := j) (by simp [htakeLen]; omega) (by simp; omega) rfl).symm
      · have hR := getElem_append_right_eq hsp (i := j) (j := j - base)
          (by simp [htakeLen]; omega) (by omega) (by simp; omega)
        rw [hR, List.getElem_take]
        exact (getElem_eq_of_eq rfl _ _ (by omega)).trans (hagT (j - base) (by omega))
    · have hL := getElem_append_right_eq hsp (i := base + t) (j := t)
        (by simp [htakeLen]; omega) (by omega) (by simp; omega)
      rw [hL, List.getElem_take]
      exact hneT.symm
    · exact hextT

/--
  **Reusable Chain-Length Bound from a Primitive Block `B_loc` in `ChainNoCF u lo hi`:**
  If `B_loc = (zL, bL, iL, IL)` is primitive in `[lo, hi)` (for `P := fun _ => True`),
  with `2 ≤ IL ≤ 39`, and `PaperIIIFBProp xL` gives `L1, L2`:
  1. `zL.length - iL ≤ L2`.
  2. Either `hi - lo ≤ L1` (i.e. `hi - lo + 1 ≤ L1 + 1`),
     OR (`iL ≤ lo + 4` AND `u.length < iL + 4`).
-/
theorem chain_primitive_bound {u : List (Fin 3)} {lo hi : Nat}
    (hch : ChainNoCF u lo hi)
    {zL : List (Fin 3)} {bL : Fin 3} {iL IL : Nat}
    (hrootL : RootedInChain u lo hi (fun _ => True) zL bL iL IL)
    (hprimL : ∀ z' c' i' I', RootedInChain u lo hi (fun _ => True) z' c' i' I' →
      blockStart zL IL ≤ blockStart z' I')
    (hIL39 : IL ≤ 39) :
    ∃ L1 L2 : Nat,
      L2 ≤ 5 ∧ L1 ≤ 11 ∧
      (IL ≤ 35 → L1 ≤ 8) ∧
      (2 * IL - L2 ≤ 41 → L1 ≤ 7) ∧
      zL.length - iL ≤ L2 ∧
      (hi - lo ≤ L1 ∨ (iL ≤ lo + 4 ∧ u.length < iL + 4)) := by
  rcases hrootL with ⟨hi_lo, hi_hi, _, hIL2, hiU, hiZ, hzL_le, hzL_ag, hzL_diff, hfixL⟩
  rcases fixesLetter_suffix_decomp hfixL with ⟨pref, x, hxlen, hzEq, hsfX2, hlast⟩
  have hlenX2 : (x ++ x.take (IL - 1)).length = 2 * IL - 1 := by
    simp only [List.length_append, List.length_take_of_le (by omega : IL - 1 ≤ x.length), hxlen]; omega
  have hzLen : zL.length = pref.length + (2 * IL - 1) := by rw [hzEq, List.length_append, hlenX2]
  have hprefLen : pref.length = blockStart zL IL := by unfold blockStart; omega
  have hCert := paperIIIFBProp_subst hxlen (paperIII_universal_cert (x := x) (by omega) (by omega) (by simpa [hxlen] using hsfX2))
  rcases hCert with ⟨k1, altK1, j1, f2, hk1_1, hk1_2, hL2, haltK1_lt, haltK1_eq, hextK1,
    ⟨hj1_1, hj1_lt, hL6, altJ1, hj1_len, haltJ1_ne, hextJ1⟩, hAbove, hL1, h35, h41, hfc2, -, -⟩
  -- 1. `pref.length + k1 ≤ iL` by `primitive_no_cf_on_branch`
  have hk1_le : pref.length + k1 ≤ iL := by
    refine Classical.byContradiction fun hgt => ?_
    exact primitive_no_cf_on_branch hch ⟨hi_lo, hi_hi, trivial, hIL2, hiU, hiZ, hzL_le, hzL_ag, hzL_diff, hfixL⟩
      hprimL hprefLen hzEq hk1_1 (by omega) (by omega) hextK1
  -- 2. `pref.length + j1 < lo` by `primitive_no_cf_on_x2`
  have hj1_lt_lo : pref.length + j1 < lo := by
    refine Classical.byContradiction fun hge => ?_
    exact primitive_no_cf_on_x2 hch hprimL hprefLen hzEq hiU hiZ hzL_ag hj1_1 hj1_len
      (by omega) (by omega) (by omega) trivial haltJ1_ne hextJ1
  refine ⟨k1 + 1 + f2.length - j1 - 1, 2 * IL - 1 - k1, hL2, hL1, fun h => (h35 h).1, h41, by omega, ?_⟩
  -- 3. Split on `pref.length + k1 = iL` vs `pref.length + k1 < iL`
  by_cases hk1_eq : pref.length + k1 = iL
  · left
    have hu_at_iL : u[iL]'hiU = altK1 :=
      branch_letter_eq_altK1 hch.1 hIL2 hxlen hzEq hsfX2 hlast hiU hiZ hzL_ag hzL_diff
        hk1_1 hk1_2 hk1_eq haltK1_lt haltK1_eq hextK1
    refine Classical.byContradiction fun hgt => ?_
    have htakeLen : ((x ++ x.take (IL - 1)).take k1).length = k1 := List.length_take_of_le (by omega)
    exact primitive_no_cf_forced hch hprimL hprefLen (by simp [htakeLen]) (by simp [htakeLen]; omega)
      (by omega) (by omega) (fun _ _ _ => trivial)
      (agree_pref_take_alt hzEq (by omega) hiU hiZ hk1_eq hzL_ag hu_at_iL) hfc2
  · by_cases hk1_lo : lo ≤ pref.length + k1
    · exfalso
      exact primitive_no_cf_on_x2 hch hprimL hprefLen hzEq hiU hiZ hzL_ag hk1_1 (by omega)
        hk1_lo (by omega) (by omega) trivial (haltK1_lt (by omega)) hextK1
    · right
      refine ⟨by omega, Classical.byContradiction fun hge4 => ?_⟩
      exact branch_above_k1_impossible hch.1 hIL2 hxlen hzEq hlast hiU hiZ hzL_ag hzL_diff
        hk1_1 (by omega) (fun _ => by omega) hAbove


/--
  **Forcing a Fixing Block of Period `≥ 66` at `m1` (Paper III, Eq. (2) & Case 2):**
  When `2 * Ihat - (2 * Ihat - 1 - bPos) ≥ 66` and `pref ++ v` branches from `zC` at `pref.length + bPos`
  and from `w` at `m1`, with `v` 13-extendable, `cf_witness_forces_block` + `block_length_inequality`
  contradicts the assumption that every rooted fixing block in `[n, n + 13)` has period `≤ 65`.
-/
theorem force_block_ge66_at_m1 {w zC pref x2 v : List (Fin 3)} {cC : Fin 3} {n m1 Ihat bPos : Nat}
    (hreg : RegularChain w n 13)
    (hbound : ∀ I, RootedFixingBlock w n 13 I → I ≤ 65)
    (hm1_ge : n ≤ m1) (hm1_lt : m1 < n + 13) (hm1_w : m1 < w.length)
    (hfixC : FixesLetter zC cC Ihat)
    (hzEq : zC = pref ++ x2) (hlenX2 : x2.length = 2 * Ihat - 1) (hIhat39 : Ihat ≤ 39)
    (hvLen : pref.length + v.length = m1 + 1)
    (hbLeX : bPos ≤ x2.length) (hbLtV : bPos < v.length) (hvDist : v.length - bPos ≤ 11)
    (hge66 : 2 * Ihat - (2 * Ihat - 1 - bPos) ≥ 66) (hdistC : 2 * Ihat - 1 - bPos ≤ 11)
    (hagB : ∀ j (hj : j < bPos), x2[j]'(by omega) = v[j]'(by omega))
    (hdiffB : (zC ++ [cC])[pref.length + bPos]'(by simp [hzEq, hlenX2]; omega) ≠ (pref ++ v)[pref.length + bPos]'(by simp; omega))
    (hagM : ∀ j (hj : j < m1), w[j]'(by omega) = (pref ++ v)[j]'(by simp; omega))
    (hdiffM : (pref ++ v)[m1]'(by simp; omega) ≠ w[m1]'hm1_w)
    (hextV : ExtendableBy v 13) :
    False := by
  rcases hreg with ⟨hwsf, hwlen, hnoCF⟩
  have hzLen : zC.length = pref.length + (2 * Ihat - 1) := by rw [hzEq, List.length_append, hlenX2]
  let alt := (pref ++ v)[m1]'(by simp; omega)
  have hPV_eq : pref ++ v = w.take m1 ++ [alt] := by
    apply List.ext_getElem
    · simp [List.length_take_of_le (by omega : m1 ≤ w.length), hvLen]
    · intro j hj1 hj2
      by_cases hjm : j < m1
      · rw [List.getElem_append_left (as := w.take m1) (by rw [List.length_take_of_le (by omega)]; omega),
            List.getElem_take]
        exact (hagM j hjm).symm
      · have hjEq : j = m1 := by simp at hj1; omega
        subst j
        rw [List.getElem_append_right (as := w.take m1) (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _)]
        simp only [List.length_take_of_le (by omega : m1 ≤ w.length), Nat.sub_self, List.getElem_cons_zero]
        rfl
  have hInitEq : pref ++ v.take (v.length - 1) = w.take m1 := by
    apply List.ext_getElem
    · simp [List.length_take_of_le (by omega : v.length - 1 ≤ v.length),
            List.length_take_of_le (by omega : m1 ≤ w.length)]; omega
    · intro j hj1 hj2
      rw [List.getElem_take]
      have hjm : j < m1 := by rw [List.length_take_of_le (by omega : m1 ≤ w.length)] at hj2; exact hj2
      rw [hagM j hjm]
      have hsp : (pref ++ v.take (v.length - 1)) ++ v.drop (v.length - 1) = pref ++ v := by
        rw [List.append_assoc, List.take_append_drop]
      exact (getElem_append_left_eq hsp.symm _ hj1 rfl).symm
  have hsfInit : FinSquareFree (pref ++ v.take (v.length - 1)) := by
    rw [hInitEq]; exact finSquareFree_take m1 hwsf
  rcases cf_prefix_forces_block (by omega) hsfInit hextV
      (by rw [hPV_eq]; exact hnoCF m1 ⟨hm1_ge, hm1_lt⟩ alt hdiffM) with
    ⟨uS, cS, Istar, hfixS, huSge, huSle, h2Is, huSag⟩
  clear hextV hnoCF hPV_eq hInitEq hsfInit
  have hIstar65 : Istar ≤ 65 := by
    apply hbound Istar
    refine ⟨uS, cS, m1, hm1_ge, hm1_lt, hm1_w, by omega, by omega, ?_, ?_, hfixS⟩
    · intro j hj
      have h1 := huSag j (by omega)
      rw [List.getElem_append_left (by omega)] at h1
      exact (hagM j hj).trans h1.symm
    · rw [huSag m1 (by omega)]
      exact hdiffM
  have hBli_ag : ∀ j (hj : j < pref.length + bPos),
      zC[j]'(by omega) = uS[j]'(by omega) := by
    intro j hj
    have h1 := huSag j (by omega)
    rw [List.getElem_append_left (by omega)] at h1
    rw [h1]
    by_cases hjp : j < pref.length
    · exact (getElem_append_left_eq hzEq _ hjp rfl).trans (List.getElem_append_left hjp).symm
    · exact (getElem_append_right_eq hzEq _ (by omega) (by omega)).trans
        ((hagB (j - pref.length) (by omega)).trans
          (getElem_append_right_eq rfl (a := pref) (b := v) _ (by omega) (by omega)).symm)
  have hBli_diff : (zC ++ [cC])[pref.length + bPos]'(by simp; omega) ≠
                   (uS ++ [cS])[pref.length + bPos]'(by simp; omega) := by
    rw [huSag (pref.length + bPos) (by omega)]
    exact hdiffB
  have hb65 : bPos ≥ 65 := by omega
  have hIhat33 : Ihat ≥ 33 := by omega
  have hd1 : zC.length - (pref.length + bPos) = 2 * Ihat - 1 - bPos := by omega
  have hd2_le : uS.length - (pref.length + bPos) ≤ 23 := by omega
  have h2Is' : 2 * Istar > (uS.length - (pref.length + bPos)) + bPos + 1 := by omega
  have hpos_d : min (Ihat - (zC.length - (pref.length + bPos))) (Istar - (uS.length - (pref.length + bPos))) > 0 := by omega
  have hbli := block_length_inequality (u₁ := zC) (u₂ := uS) (b₁ := cC) (b₂ := cS)
    (k := pref.length + bPos) (by omega) (by omega) hBli_ag hBli_diff hfixC hfixS hpos_d
  dsimp only at hbli
  have hd_eq : min (Ihat - (zC.length - (pref.length + bPos))) (Istar - (uS.length - (pref.length + bPos))) =
               min (Ihat - (2 * Ihat - 1 - bPos)) (Istar - (uS.length - (pref.length + bPos))) := by
    rw [hd1]
  rw [hd_eq] at hbli
  clear hpos_d hd_eq hBli_ag hBli_diff hfixC hfixS hzEq hagB hdiffB hagM hdiffM huSag hwsf hbound
  omega

/-- Case 1 of Paper III Theorem 1: primitive block `B̂` is rooted at `kstar < m1`. -/
private theorem paperIII_case1 {w zB zC : List (Fin 3)} {bB cC : Fin 3}
    {n m1 I kstar Ihat : Nat}
    (hreg : RegularChain w n 13)
    (hbound : ∀ J, RootedFixingBlock w n 13 J → J ≤ 65)
    (hm1_ge : n ≤ m1) (hm1_lt : m1 < n + 13) (hI_le65 : I ≤ 65)
    (hm1_w : m1 < w.length) (hm1_zB : m1 ≤ zB.length) (hzB_le : zB.length ≤ m1 + 13)
    (hzB_ag : ∀ j (hj : j < m1), w[j]'(by omega) = zB[j]'(by omega))
    (hfixB : FixesLetter zB bB I)
    (hrootC : RootedInChain w n (n + 13) (fun i => i ≠ m1) zC cC kstar Ihat)
    (hprimC : ∀ z' c' i' I', RootedInChain w n (n + 13) (fun i => i ≠ m1) z' c' i' I' →
      blockStart zC Ihat ≤ blockStart z' I')
    (hIhat_leI : Ihat ≤ I) (hCase1 : kstar < m1) :
    False := by
  have hchW : ChainNoCF w n (n + 13) := regularChain_to_chainNoCF hreg
  have hwlen : n + 13 ≤ w.length := by rcases hchW with ⟨_, h, _⟩; exact h
  rcases hrootC with ⟨hk_ge, hk_lt, hk_ne_m1, hIhat_ge2, hkW, hkZ, hzC_le, hzC_ag, hzC_diff, hfixC⟩
  have hrootC_full : RootedInChain w n (n + 13) (fun i => i ≠ m1) zC cC kstar Ihat :=
    ⟨hk_ge, hk_lt, hk_ne_m1, hIhat_ge2, hkW, hkZ, hzC_le, hzC_ag, hzC_diff, hfixC⟩
  -- Step 1.1: `Ihat ≤ 39` by BLI between `B` (at `m1 > kstar`) and `B̂` (at `kstar`).
  have hB_ag_k : ∀ j (hj : j < kstar), zB[j]'(by omega) = zC[j]'(by omega) := by
    intro j hj; rw [← hzB_ag j (by omega), hzC_ag j hj]
  have hB_diff_k : (zB ++ [bB])[kstar]'(by simp; omega) ≠ (zC ++ [cC])[kstar]'(by simp; omega) := by
    have hL : (zB ++ [bB])[kstar]'(by simp; omega) = w[kstar]'hkW := by
      rw [List.getElem_append_left (by omega), ← hzB_ag kstar hCase1]
    rw [hL]; exact fun e => hzC_diff e.symm
  have hIhat_39 : Ihat ≤ 39 := by
    by_cases h25 : Ihat ≤ 25
    · omega
    · have hbli := block_length_inequality (u₁ := zB) (u₂ := zC) (b₁ := bB) (b₂ := cC)
        (k := kstar) (by omega) hkZ hB_ag_k hB_diff_k hfixB hfixC (by omega)
      dsimp only at hbli; omega
  -- Unpack universal certificate `PaperIIIFBProp` for `B̂` (`2 ≤ Ihat ≤ 39`).
  rcases fixesLetter_suffix_decomp hfixC with ⟨pref, x, hxlen, hzEq, hsfX2, hlast⟩
  have hlenX2 : (x ++ x.take (Ihat - 1)).length = 2 * Ihat - 1 := by
    simp only [List.length_append, List.length_take_of_le (by omega : Ihat - 1 ≤ x.length), hxlen]; omega
  have hzLen : zC.length = pref.length + (2 * Ihat - 1) := by rw [hzEq, List.length_append, hlenX2]
  have hprefLen : pref.length = blockStart zC Ihat := by unfold blockStart; omega
  have hCert := paperIIIFBProp_subst hxlen (paperIII_universal_cert (x := x) (by omega) (by omega) (by simpa [hxlen] using hsfX2))
  rcases hCert with ⟨k1, altK1, j1, f2, hk1_1, hk1_2, hL2, haltK1_lt, haltK1_eq, hextK1,
    ⟨hj1_1, hj1_lt, hL6, altJ1, hj1_len, haltJ1_ne, hextJ1⟩, hAbove, hL1, h35, -, hfc2, h34, -⟩
  -- Step 1.2: `pref.length + k1 ≤ kstar` by `primitive_no_cf_on_branch`.
  have hk1_le : pref.length + k1 ≤ kstar := by
    refine Classical.byContradiction fun hgt => ?_
    exact primitive_no_cf_on_branch hchW hrootC_full hprimC hprefLen hzEq hk1_1 (by omega) (by omega) hextK1
  -- Step 1.3: `Ihat ≤ 35` (hence `L1 ≤ 8` and `L6 ≤ 8`)!
  have hIhat_35 : Ihat ≤ 35 := by
    by_cases h25 : Ihat ≤ 25
    · omega
    · have hbli := block_length_inequality (u₁ := zB) (u₂ := zC) (b₁ := bB) (b₂ := cC)
        (k := kstar) (by omega) hkZ hB_ag_k hB_diff_k hfixB hfixC (by omega)
      dsimp only at hbli; omega
  have hL1_8 : k1 + 1 + f2.length - j1 - 1 ≤ 8 := (h35 hIhat_35).1
  have hL6_8 : 2 * Ihat - 1 - j1 ≤ 8 := (h35 hIhat_35).2
  -- Step 1.4: `pref.length + j1 < n` by `primitive_no_cf_on_x2`.
  have hj1_lt_n : pref.length + j1 < n := by
    refine Classical.byContradiction fun hge => ?_
    exact primitive_no_cf_on_x2 hchW hprimC hprefLen hzEq hkW hkZ hzC_ag hj1_1 hj1_len
      (by omega) (by omega) (by omega) (by omega) haltJ1_ne hextJ1
  -- Step 1.5: `pref.length + k1 = kstar` by `branch_above_k1_impossible`.
  have hk1_eq : pref.length + k1 = kstar := by
    refine Classical.byContradiction fun hne => ?_
    exact branch_above_k1_impossible hchW.1 hIhat_ge2 hxlen hzEq hlast hkW hkZ hzC_ag hzC_diff
      hk1_1 (by omega) (fun _ => by omega) hAbove
  -- Step 1.6: `w[kstar] = altK1`, and `w` follows `f2` to `j2pos = kstar + 1 + f2.length ≤ n + 8`.
  have hw_at_k : w[kstar]'hkW = altK1 :=
    branch_letter_eq_altK1 hchW.1 hIhat_ge2 hxlen hzEq hsfX2 hlast hkW hkZ hzC_ag hzC_diff
      hk1_1 hk1_2 hk1_eq haltK1_lt haltK1_eq hextK1
  have htakeK1 : ((x ++ x.take (Ihat - 1)).take k1).length = k1 := List.length_take_of_le (by omega)
  have hag_u0 := agree_pref_take_alt hzEq (by omega : k1 ≤ (x ++ x.take (Ihat - 1)).length) hkW hkZ hk1_eq hzC_ag hw_at_k
  have hj2_le : kstar + 1 + f2.length ≤ n + 8 := by omega
  have hFollowF2 : ∀ t (ht : t < f2.length), w[kstar + 1 + t]'(by omega) = f2[t]'ht := by
    rcases follow_or_first_mismatch (u := w) (f := f2) (base := kstar + 1) (by omega) with hall | ⟨t, ht, hagT, hneT⟩
    · exact hall
    · exfalso
      apply hfc2.2.1 t ht (w[kstar + 1 + t]'(by omega)) hneT
      have htakeT : (f2.take t).length = t := List.length_take_of_le (by omega)
      apply extendableBy_suffix_of_word (pref := pref) hchW.1 (by simp [htakeK1, htakeT]; omega)
      intro j hj
      have hjLen : j < k1 + 1 + t + 1 := by simp [htakeK1, htakeT] at hj; omega
      by_cases hjb : j < k1 + 1
      · have h1 := hag_u0 (pref.length + j) (by omega)
        rw [h1, getElem_append_right_eq rfl (a := pref) (b := (x ++ x.take (Ihat - 1)).take k1 ++ [altK1])
              (by simp [htakeK1]; omega) (by simp [htakeK1]; omega) rfl]
        rw [List.getElem_append_left (as := (x ++ x.take (Ihat - 1)).take k1 ++ [altK1] ++ f2.take t) (by simp [htakeK1, htakeT]; omega),
            List.getElem_append_left (as := (x ++ x.take (Ihat - 1)).take k1 ++ [altK1]) (by simp [htakeK1]; omega)]
      · by_cases hjt : j < k1 + 1 + t
        · rw [List.getElem_append_left (by simp [htakeK1, htakeT]; omega),
              List.getElem_append_right (by simp [htakeK1]; omega), List.getElem_take]
          exact (getElem_eq_of_eq rfl _ _ (by omega)).trans
            ((hagT (j - (k1 + 1)) (by omega)).trans (getElem_eq_of_eq rfl _ _ (by simp [htakeK1])))
        · have hR := getElem_append_singleton_last rfl
            (a := (x ++ x.take (Ihat - 1)).take k1 ++ [altK1] ++ f2.take t) (x := w[kstar + 1 + t]'(by omega))
            hj (by simp [htakeK1, htakeT]; omega)
          exact (getElem_eq_of_eq rfl _ _ (by omega)).trans hR.symm
  -- Step 1.7: At `j2pos = kstar + 1 + f2.length ≤ n + 8 < n + 13`, `uJ2` has two 13-extendable continuations `b1 ≠ b2`.
  let uJ2 := (x ++ x.take (Ihat - 1)).take k1 ++ [altK1] ++ f2
  have huJ2Len : uJ2.length = k1 + 1 + f2.length := by simp [uJ2, htakeK1]; omega
  let j2pos := kstar + 1 + f2.length
  have hj2W : j2pos < w.length := by omega
  have hspJ2 : pref ++ uJ2 = (pref ++ ((x ++ x.take (Ihat - 1)).take k1 ++ [altK1])) ++ f2 := by
    simp only [uJ2, List.append_assoc]
  have hag_j2 : ∀ j (hj : j < j2pos),
      w[j]'(by omega) = (pref ++ uJ2)[j]'(by simp [huJ2Len]; omega) := by
    intro j hj
    by_cases hjb : j < kstar + 1
    · rw [hag_u0 j hjb]
      exact (getElem_append_left_eq hspJ2 (i := j) (j := j) (by simp [huJ2Len]; omega)
        (by simp [htakeK1]; omega) rfl).symm
    · have hR := getElem_append_right_eq hspJ2 (i := j) (j := j - (kstar + 1))
        (by simp [huJ2Len]; omega) (by omega) (by simp [htakeK1]; omega)
      rw [hR]
      exact (getElem_eq_of_eq rfl _ _ (by omega)).trans (hFollowF2 (j - (kstar + 1)) (by omega))
  rcases hfc2 with ⟨_, _, b1, b2, hb12, heb1, heb2⟩
  have hChoose2 : ∃ bAlt : Fin 3, bAlt ≠ w[j2pos]'hj2W ∧ ExtendableBy (uJ2 ++ [bAlt]) 13 := by
    by_cases h1 : b1 = w[j2pos]'hj2W
    · exact ⟨b2, fun e => hb12 (h1.trans e.symm), heb2⟩
    · exact ⟨b1, h1, heb1⟩
  rcases hChoose2 with ⟨bAlt, hbAlt_ne, hbAlt_ext⟩
  have hspJ2B : pref ++ (uJ2 ++ [bAlt]) = (pref ++ uJ2) ++ [bAlt] := (List.append_assoc _ _ _).symm
  by_cases hj2_ne_m1 : j2pos ≠ m1
  · -- `j2pos ∈ S`, so `primitive_no_cf_at` gives `False`!
    apply primitive_no_cf_at (v := uJ2 ++ [bAlt]) hchW hprimC hprefLen (by omega) (by omega) hj2_ne_m1 hj2W
      (by simp [huJ2Len]; omega) (by simp [huJ2Len]; omega)
    · intro j hj
      rw [hag_j2 j hj]
      exact (getElem_append_left_eq hspJ2B (i := j) (j := j) (by simp [huJ2Len]; omega)
        (by simp [huJ2Len]; omega) rfl).symm
    · have hL := getElem_append_singleton_last hspJ2B (i := j2pos) (by simp [huJ2Len]; omega) (by simp [huJ2Len]; omega)
      rw [hL]; exact hbAlt_ne
    · exact hbAlt_ext
  · -- `j2pos = m1`!
    have hj2_eq_m1 : j2pos = m1 := Classical.byContradiction hj2_ne_m1
    by_cases h66 : 2 * Ihat - (2 * Ihat - 1 - k1) ≥ 66
    · -- `2 * Ihat - L2 ≥ 66` → `force_block_ge66_at_m1` gives `False`!
      apply force_block_ge66_at_m1 (v := uJ2 ++ [bAlt]) hreg hbound hm1_ge hm1_lt hm1_w hfixC hzEq hlenX2 hIhat_39
        (by simp [huJ2Len]; omega) (by omega) (by simp [huJ2Len]; omega) (by simp [huJ2Len]; omega)
        h66 (by omega)
      · intro j hj
        rw [List.getElem_append_left (as := uJ2) (by simp [huJ2Len]; omega),
            List.getElem_append_left (as := (x ++ x.take (Ihat - 1)).take k1 ++ [altK1]) (by simp [htakeK1]; omega),
            List.getElem_append_left (as := (x ++ x.take (Ihat - 1)).take k1) (by simp [htakeK1]; omega),
            List.getElem_take]
      · have hR : (pref ++ (uJ2 ++ [bAlt]))[pref.length + k1]'(by simp [huJ2Len]; omega) = altK1 := by
          have h1 := getElem_append_right_eq rfl (a := pref) (b := uJ2 ++ [bAlt])
            (i := pref.length + k1) (j := k1) (by simp [huJ2Len]; omega) (by simp [huJ2Len]; omega) rfl
          rw [h1, List.getElem_append_left (as := uJ2) (by simp [huJ2Len]; omega),
              List.getElem_append_left (as := (x ++ x.take (Ihat - 1)).take k1 ++ [altK1]) (by simp [htakeK1])]
          exact getElem_append_singleton_last rfl (a := (x ++ x.take (Ihat - 1)).take k1) (x := altK1)
            (i := k1) (by simp [htakeK1]) (by omega)
        rw [hR]
        by_cases hend : k1 = 2 * Ihat - 1
        · have hL := getElem_append_singleton_last rfl (a := zC) (x := cC) (i := pref.length + k1) (by simp; omega) (by omega)
          rw [hL, ← hlast]
          exact fun e => haltK1_eq hend (by omega) e.symm
        · rw [List.getElem_append_left (by omega), getElem_append_right_eq hzEq (j := k1) _ (by omega) rfl]
          exact fun e => haltK1_lt (by omega) e.symm
      · intro j hj
        rw [hag_j2 j (by omega)]
        exact (getElem_append_left_eq hspJ2B (i := j) (j := j) (by simp [huJ2Len]; omega)
          (by simp [huJ2Len]; omega) rfl).symm
      · have hL := getElem_append_singleton_last hspJ2B (i := m1) (by simp [huJ2Len]; omega) (by simp [huJ2Len]; omega)
        rw [hL]; exact fun e => hbAlt_ne (e.trans (getElem_eq_of_eq rfl _ _ hj2_eq_m1.symm))
      · exact hbAlt_ext
    · -- `2 * Ihat - L2 < 66` → by `Fin 3` pigeonhole, `w[m1] ∈ {b1, b2}`, so `h34` gives `f3`!
      have hw_prev_eq : w[m1 - 1]'(by omega) = uJ2[uJ2.length - 1]'(by omega) := by
        rw [hag_j2 (m1 - 1) (by omega)]
        exact getElem_append_right_eq rfl (a := pref) (b := uJ2) _ (by omega) (by omega)
      have hne_last : ∀ (b : Fin 3), ExtendableBy (uJ2 ++ [b]) 13 → b ≠ uJ2[uJ2.length - 1]'(by omega) := by
        intro b heb
        have h1 := finSquareFree_adj_ne (extendableBy_zero_of 13 _ heb) (i := uJ2.length - 1) (by simp; omega)
        have hL := getElem_append_right_eq rfl (a := uJ2) (b := [b])
          (i := uJ2.length - 1 + 1) (j := 0) (by simp; omega) (by simp) (by omega)
        have hR : (uJ2 ++ [b])[uJ2.length - 1]'(by simp; omega) = uJ2[uJ2.length - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [hL, hR] at h1; exact h1
      have hwm1_ne_prev : w[m1]'hm1_w ≠ uJ2[uJ2.length - 1]'(by omega) := by
        rw [← hw_prev_eq]
        have h1 := finSquareFree_adj_ne hchW.1 (i := m1 - 1) (by omega)
        exact fun e => h1 ((getElem_eq_of_eq rfl _ _ (by omega)).trans e)
      have hwm1_ext : ExtendableBy (uJ2 ++ [w[m1]'hm1_w]) 13 := by
        rcases fin3_eq_or_of_ne hb12 (hne_last b1 heb1) (hne_last b2 heb2) hwm1_ne_prev with heq | heq
        · rw [heq]; exact heb1
        · rw [heq]; exact heb2
      rcases h34 (by omega) (w[m1]'hm1_w) hwm1_ext with ⟨f3, hL3, hfc3⟩
      have hspM1 : pref ++ (uJ2 ++ [w[m1]'hm1_w]) = (pref ++ uJ2) ++ [w[m1]'hm1_w] :=
        (List.append_assoc _ _ _).symm
      exact primitive_no_cf_forced (v0 := uJ2 ++ [w[m1]'hm1_w]) (base := m1 + 1) hchW hprimC hprefLen
        (by simp [huJ2Len]) (by simp [huJ2Len]; omega)
        (by omega) (by omega) (fun pos hpos _ => by omega)
        (fun j hj => by
          by_cases hjm : j < m1
          · rw [hag_j2 j (by omega)]
            exact (getElem_append_left_eq hspM1 (i := j) (j := j) (by simp [huJ2Len]; omega)
              (by simp [huJ2Len]; omega) rfl).symm
          · have hR := getElem_append_right_eq hspM1 (i := j) (j := 0)
              (by simp [huJ2Len]; omega) (by simp) (by simp [huJ2Len]; omega)
            exact (getElem_eq_of_eq rfl _ _ (by omega)).trans hR.symm)
        hfc3

/-- Case 2, Step 2.1–2.2 of Paper III Theorem 1: if `m1 < kstar`, then `Ihat ≤ 39`. -/
private theorem paperIII_case2_bound39 {w zB zC : List (Fin 3)} {bB cC : Fin 3}
    {n m1 I kstar Ihat : Nat}
    (hreg : RegularChain w n 13)
    (hm1_ge : n ≤ m1) (hm1_lt : m1 < n + 13) (hI_le65 : I ≤ 65)
    (hm1_w : m1 < w.length) (hm1_zB : m1 ≤ zB.length) (hzB_le : zB.length ≤ m1 + 13)
    (hzB_ag : ∀ j (hj : j < m1), w[j]'(by omega) = zB[j]'(by omega))
    (hzB_diff : (zB ++ [bB])[m1]'(by simp; omega) ≠ w[m1]'hm1_w)
    (hfixB : FixesLetter zB bB I)
    (hrootC : RootedInChain w n (n + 13) (fun i => i ≠ m1) zC cC kstar Ihat)
    (hprimC : ∀ z' c' i' I', RootedInChain w n (n + 13) (fun i => i ≠ m1) z' c' i' I' →
      blockStart zC Ihat ≤ blockStart z' I')
    (hIhat_leI : Ihat ≤ I) (hm1_lt_k : m1 < kstar) :
    Ihat ≤ 39 := by
  have hchW : ChainNoCF w n (n + 13) := regularChain_to_chainNoCF hreg
  rcases hrootC with ⟨hk_ge, hk_lt, hk_ne_m1, hIhat_ge2, hkW, hkZ, hzC_le, hzC_ag, hzC_diff, hfixC⟩
  have hrootC_full : RootedInChain w n (n + 13) (fun i => i ≠ m1) zC cC kstar Ihat :=
    ⟨hk_ge, hk_lt, hk_ne_m1, hIhat_ge2, hkW, hkZ, hzC_le, hzC_ag, hzC_diff, hfixC⟩
  have hB_ag_m1 : ∀ j (hj : j < m1), zB[j]'(by omega) = zC[j]'(by omega) := by
    intro j hj; rw [← hzB_ag j hj, hzC_ag j (by omega)]
  have hB_diff_m1 : (zB ++ [bB])[m1]'(by simp; omega) ≠ (zC ++ [cC])[m1]'(by simp; omega) := by
    have hR : (zC ++ [cC])[m1]'(by simp; omega) = w[m1]'hm1_w := by
      rw [List.getElem_append_left (by omega), ← hzC_ag m1 hm1_lt_k]
    rw [hR]; exact hzB_diff
  -- Step 2.1: `Ihat ≤ 45` by BLI between `B` (at `m1`) and `B̂` (at `kstar > m1`).
  have hIhat_45 : Ihat ≤ 45 := by
    by_cases h25 : Ihat ≤ 25
    · omega
    · have hbli := block_length_inequality (u₁ := zB) (u₂ := zC) (b₁ := bB) (b₂ := cC)
        (k := m1) hm1_zB (by omega) hB_ag_m1 hB_diff_m1 hfixB hfixC (by omega)
      dsimp only at hbli; omega
  -- Step 2.2: Rule out `40 ≤ Ihat ≤ 45` via `C''` and `C'`!
  refine Classical.byContradiction fun hge40 => ?_
  have hzC_dist : zC.length - kstar ≤ (if Ihat = 40 then 5 else if Ihat = 41 then 8 else 9) := by
    by_cases h40 : Ihat = 40
    · simp only [h40, ↓reduceIte]
      rcases fixesLetter_suffix_decomp hfixC with ⟨pref, x, hxlen, hzEq, hsfX2, -⟩
      have hlenX2 : (x ++ x.take (Ihat - 1)).length = 2 * Ihat - 1 := by
        simp only [List.length_append, List.length_take_of_le (by omega : Ihat - 1 ≤ x.length), hxlen]; omega
      have hzLen : zC.length = pref.length + (2 * Ihat - 1) := by rw [hzEq, List.length_append, hlenX2]
      have hprefLen : pref.length = blockStart zC Ihat := by unfold blockStart; omega
      have hCert40 := paperIIIFBProp40_subst hxlen (paperIII_universal_cert40 (x := x) (by omega) (by simpa [hxlen] using hsfX2))
      rcases hCert40 with ⟨k1, altK1, hk1_1, hk1_2, hL2, -, -, hextK1⟩
      have hk1_le : pref.length + k1 ≤ kstar := by
        refine Classical.byContradiction fun hgt => ?_
        exact primitive_no_cf_on_branch hchW hrootC_full hprimC hprefLen hzEq hk1_1 (by omega) (by omega) hextK1
      omega
    · simp only [h40, ↓reduceIte]
      by_cases hC22 : kstar + 1 < zC.length
      · have hkZ_lt : kstar < zC.length := by omega
        have hzC_k : zC[kstar]'hkZ_lt ≠ w[kstar]'hkW := by
          have hEq : (zC ++ [cC])[kstar]'(by simp; omega) = zC[kstar]'hkZ_lt := List.getElem_append_left hkZ_lt
          rw [← hEq]; exact hzC_diff
        have hchC22 : ChainNoCF zC (kstar + 1) zC.length :=
          chainNoCF_branch hreg hk_ge hk_lt hfixC.1 hkZ_lt hzC_ag hzC_k
        rcases chainNoCF_has_rooted_ge2 (P := fun _ => True) hchC22 (Nat.le_refl _) hC22 trivial with ⟨z0, c0, I0, hr0⟩
        rcases exists_primitive_in_chain ⟨z0, c0, kstar + 1, I0, hr0⟩ with ⟨zD, dD, iD, ID, hrootD, hprimD⟩
        rcases hrootD with ⟨hiD_lo, hiD_hi, _, hID2, hiDU, hiDZ, hzD_le, hzD_ag, hzD_diff, hfixD⟩
        have hzD_le_k13 : zD.length ≤ kstar + 13 := by
          refine Classical.byContradiction fun hgt13 => ?_
          rcases hreg with ⟨_, _, hnoCF⟩
          apply hnoCF kstar ⟨hk_ge, hk_lt⟩ (zC[kstar]'hkZ_lt) hzC_k
          have hTakeLen : (w.take kstar ++ [zC[kstar]'hkZ_lt]).length = kstar + 1 := by
            simp [List.length_take_of_le (by omega : kstar ≤ w.length)]
          apply extendableBy_of_sf_extension 13 (w.take kstar ++ [zC[kstar]'hkZ_lt]) (zD.take (kstar + 1 + 13))
            (finSquareFree_take (kstar + 1 + 13) hfixD.1)
            (by rw [List.length_take_of_le (by omega), hTakeLen])
          intro j hj
          rw [List.getElem_take]
          have hj1 : j < kstar + 1 := by rw [hTakeLen] at hj; exact hj
          rw [← hzD_ag j (by omega)]
          by_cases hjk : j < kstar
          · rw [List.getElem_append_left (by simp [List.length_take_of_le (by omega : kstar ≤ w.length)]; omega),
                List.getElem_take, hzC_ag j hjk]
          · have hjEq : j = kstar := by omega
            subst j
            rw [List.getElem_append_right (by simp [List.length_take_of_le (by omega : kstar ≤ w.length)])]
            simp [List.length_take_of_le (by omega : kstar ≤ w.length)]
        have hRootD_S : RootedInChain w n (n + 13) (fun i => i ≠ m1) zD dD kstar ID := by
          refine ⟨hk_ge, hk_lt, hk_ne_m1, hID2, hkW, by omega, hzD_le_k13,
            fun j hj => by rw [hzC_ag j hj, hzD_ag j (by omega)],
            by rw [List.getElem_append_left (by omega), ← hzD_ag kstar (by omega)]; exact hzC_k,
            hfixD⟩
        have hprim_CD := hprimC zD dD kstar ID hRootD_S
        unfold blockStart at hprim_CD
        have hDC_diff : (zD ++ [dD])[iD]'(by simp; omega) ≠ (zC ++ [cC])[iD]'(by simp; omega) := by
          have hR : (zC ++ [cC])[iD]'(by simp; omega) = zC[iD]'hiDU := List.getElem_append_left hiDU
          rw [hR]; exact hzD_diff
        have hID_le : ID ≤ Ihat := by
          refine Classical.byContradiction fun hgt => ?_
          have := hfixC.2.2.1
          have := hfixD.2.2.1
          have hbli := block_length_inequality (u₁ := zC) (u₂ := zD) (b₁ := cC) (b₂ := dD)
            (k := iD) (by omega) hiDZ hzD_ag (fun e => hDC_diff e.symm) hfixC hfixD (by omega)
          dsimp only at hbli; omega
        have hID_28 : ID ≤ 28 := by
          by_cases h13 : ID ≤ 12
          · omega
          · have hbli := block_length_inequality (u₁ := zD) (u₂ := zC) (b₁ := dD) (b₂ := cC)
              (k := iD) hiDZ (by omega) (fun j hj => (hzD_ag j hj).symm) hDC_diff hfixD hfixC (by omega)
            dsimp only at hbli; omega
        rcases chain_primitive_bound hchC22
          ⟨hiD_lo, hiD_hi, trivial, hID2, hiDU, hiDZ, hzD_le, hzD_ag, hzD_diff, hfixD⟩
          hprimD (by omega) with ⟨L1D, L2D, hL2D, _, h35D, h41D, hzD_L2, hBoundD⟩
        have hL1D_8 : L1D ≤ 8 := h35D (by omega)
        have h2ID_le : 2 * ID - L2D ≤ Ihat := by
          by_cases h13 : ID ≤ 12
          · omega
          · have hbli := block_length_inequality (u₁ := zD) (u₂ := zC) (b₁ := dD) (b₂ := cC)
              (k := iD) hiDZ (by omega) (fun j hj => (hzD_ag j hj).symm) hDC_diff hfixD hfixC (by omega)
            dsimp only at hbli; omega
        by_cases h41 : Ihat = 41
        · simp only [h41, ↓reduceIte]
          have hL1D_7 : L1D ≤ 7 := h41D (by omega)
          rcases hBoundD with h1 | ⟨h1, h2⟩ <;> omega
        · simp only [h41, ↓reduceIte]
          rcases hBoundD with h1 | ⟨h1, h2⟩ <;> omega
      · by_cases h41 : Ihat = 41 <;> simp [h41] <;> omega
  have hk_dist : kstar - m1 ≤ (if Ihat ≤ 41 then 8 else 9) := by
    by_cases hC12 : m1 + 1 < kstar
    · have hchC12 : ChainNoCF w (m1 + 1) kstar := chainNoCF_sub hchW (by omega) (by omega)
      rcases chainNoCF_has_rooted_ge2 (P := fun _ => True) hchC12 (Nat.le_refl _) hC12 trivial with ⟨z0, c0, I0, hr0⟩
      rcases exists_primitive_in_chain ⟨z0, c0, m1 + 1, I0, hr0⟩ with ⟨zP, dP, iP, IP, hrootP, hprimP⟩
      rcases hrootP with ⟨hiP_lo, hiP_hi, _, hIP2, hiPW, hiPZ, hzP_le, hzP_ag, hzP_diff, hfixP⟩
      have hRootP_S : RootedInChain w n (n + 13) (fun i => i ≠ m1) zP dP iP IP :=
        ⟨by omega, by omega, by omega, hIP2, hiPW, hiPZ, hzP_le, hzP_ag, hzP_diff, hfixP⟩
      have hprim_CP := hprimC zP dP iP IP hRootP_S
      unfold blockStart at hprim_CP
      have hPC_ag : ∀ j (hj : j < iP), zP[j]'(by omega) = zC[j]'(by omega) := by
        intro j hj; rw [← hzP_ag j hj, hzC_ag j (by omega)]
      have hPC_diff : (zP ++ [dP])[iP]'(by simp; omega) ≠ (zC ++ [cC])[iP]'(by simp; omega) := by
        have hR : (zC ++ [cC])[iP]'(by simp; omega) = w[iP]'hiPW := by
          rw [List.getElem_append_left (by omega), ← hzC_ag iP hiP_hi]
        rw [hR]; exact hzP_diff
      have hIP_le : IP ≤ Ihat := by
        refine Classical.byContradiction fun hgt => ?_
        have := hfixC.2.2.1
        have := hfixP.2.2.1
        have hbli := block_length_inequality (u₁ := zC) (u₂ := zP) (b₁ := cC) (b₂ := dP)
          (k := iP) (by omega) hiPZ (fun j hj => (hPC_ag j hj).symm)
          (fun e => hPC_diff e.symm) hfixC hfixP (by omega)
        dsimp only at hbli; omega
      have hIP_29 : IP ≤ 29 := by
        by_cases h25 : IP ≤ 24
        · omega
        · have hbli := block_length_inequality (u₁ := zP) (u₂ := zC) (b₁ := dP) (b₂ := cC)
            (k := iP) hiPZ (by omega) hPC_ag hPC_diff hfixP hfixC (by omega)
          dsimp only at hbli; omega
      rcases chain_primitive_bound hchC12
        ⟨hiP_lo, hiP_hi, trivial, hIP2, hiPW, hiPZ, hzP_le, hzP_ag, hzP_diff, hfixP⟩
        hprimP (by omega) with ⟨L1P, L2P, hL2P, _, h35P, h41P, hzP_L2, hBoundP⟩
      have hL1P_8 : L1P ≤ 8 := h35P (by omega)
      have hBoundP_8 : kstar - m1 ≤ L1P + 1 ∨ kstar - m1 ≤ 8 := by
        rcases hBoundP with h1 | ⟨h1, h2⟩
        · left; omega
        · right; rcases hchW with ⟨_, hwlen, _⟩; omega
      by_cases h41 : Ihat ≤ 41
      · simp only [h41, ↓reduceIte]
        have hzC_iP : zC.length - iP ≤ 19 := by
          by_cases h40 : Ihat = 40
          · simp [h40] at hzC_dist; omega
          · have h41eq : Ihat = 41 := by omega
            simp [h41eq] at hzC_dist; omega
        have hL1P_7 : L1P ≤ 7 := by
          by_cases h20 : IP ≤ 20
          · exact h41P (by omega)
          · have hbli := block_length_inequality (u₁ := zP) (u₂ := zC) (b₁ := dP) (b₂ := cC)
              (k := iP) hiPZ (by omega) hPC_ag hPC_diff hfixP hfixC (by omega)
            dsimp only at hbli
            exact h41P (by omega)
        rcases hBoundP_8 with h1 | h2 <;> omega
      · simp only [h41, ↓reduceIte]
        rcases hBoundP_8 with h1 | h2 <;> omega
    · by_cases h41 : Ihat ≤ 41 <;> simp [h41] <;> omega
  have hbli := block_length_inequality (u₁ := zB) (u₂ := zC) (b₁ := bB) (b₂ := cC)
    (k := m1) hm1_zB (by omega) hB_ag_m1 hB_diff_m1 hfixB hfixC (by omega)
  dsimp only at hbli
  by_cases h40 : Ihat = 40
  · simp [h40] at hzC_dist hk_dist; omega
  · by_cases h41 : Ihat = 41
    · simp [h41] at hzC_dist hk_dist; omega
    · simp [h40, h41, show ¬ (Ihat ≤ 41) by omega] at hzC_dist hk_dist; omega

/-- Case 2, Step 2.3 of Paper III Theorem 1: `m1 < kstar` and `Ihat ≤ 39`. -/
private theorem paperIII_case2 {w zC : List (Fin 3)} {cC : Fin 3}
    {n m1 kstar Ihat : Nat}
    (hreg : RegularChain w n 13)
    (hbound : ∀ J, RootedFixingBlock w n 13 J → J ≤ 65)
    (hm1_ge : n ≤ m1) (hm1_lt : m1 < n + 13) (hm1_w : m1 < w.length)
    (hrootC : RootedInChain w n (n + 13) (fun i => i ≠ m1) zC cC kstar Ihat)
    (hprimC : ∀ z' c' i' I', RootedInChain w n (n + 13) (fun i => i ≠ m1) z' c' i' I' →
      blockStart zC Ihat ≤ blockStart z' I')
    (hm1_lt_k : m1 < kstar) (hIhat_39 : Ihat ≤ 39) :
    False := by
  have hchW : ChainNoCF w n (n + 13) := regularChain_to_chainNoCF hreg
  have hwlen : n + 13 ≤ w.length := by rcases hchW with ⟨_, h, _⟩; exact h
  rcases hrootC with ⟨hk_ge, hk_lt, hk_ne_m1, hIhat_ge2, hkW, hkZ, hzC_le, hzC_ag, hzC_diff, hfixC⟩
  have hrootC_full : RootedInChain w n (n + 13) (fun i => i ≠ m1) zC cC kstar Ihat :=
    ⟨hk_ge, hk_lt, hk_ne_m1, hIhat_ge2, hkW, hkZ, hzC_le, hzC_ag, hzC_diff, hfixC⟩
  rcases fixesLetter_suffix_decomp hfixC with ⟨pref, x, hxlen, hzEq, hsfX2, hlast⟩
  have hlenX2 : (x ++ x.take (Ihat - 1)).length = 2 * Ihat - 1 := by
    simp only [List.length_append, List.length_take_of_le (by omega : Ihat - 1 ≤ x.length), hxlen]; omega
  have hzLen : zC.length = pref.length + (2 * Ihat - 1) := by rw [hzEq, List.length_append, hlenX2]
  have hprefLen : pref.length = blockStart zC Ihat := by unfold blockStart; omega
  have hCert := paperIIIFBProp_subst hxlen (paperIII_universal_cert (x := x) (by omega) (by omega) (by simpa [hxlen] using hsfX2))
  rcases hCert with ⟨k1, altK1, j1, f2, hk1_1, hk1_2, hL2, haltK1_lt, haltK1_eq, hextK1,
    ⟨hj1_1, hj1_lt, hL6, altJ1, hj1_len, haltJ1_ne, hextJ1⟩, hAbove, hL1, -, -, hfc2, -, hJ0⟩
  -- `pref.length + k1 ≤ kstar` by `primitive_no_cf_on_branch`.
  have hk1_le : pref.length + k1 ≤ kstar := by
    refine Classical.byContradiction fun hgt => ?_
    exact primitive_no_cf_on_branch hchW hrootC_full hprimC hprefLen hzEq hk1_1 (by omega) (by omega) hextK1
  -- `pref.length + j1` cannot be in `[n, n + 13) \ {m1}`, so either `< n` or `= m1`!
  have hj1_cases : pref.length + j1 < n ∨ pref.length + j1 = m1 := by
    by_cases hlt : pref.length + j1 < n
    · exact Or.inl hlt
    · by_cases heq : pref.length + j1 = m1
      · exact Or.inr heq
      · exfalso
        exact primitive_no_cf_on_x2 hchW hprimC hprefLen hzEq hkW hkZ hzC_ag hj1_1 hj1_len
          (by omega) (by omega) (by omega) heq haltJ1_ne hextJ1
  -- Helper: once `pref.length + k1 = kstar`, `pref.length + k1 + 1 + f2.length < n + 13` is impossible!
  have hNoJ2InRange : pref.length + k1 = kstar → pref.length + k1 + 1 + f2.length < n + 13 → False := by
    intro hk1_eq hj2_lt
    have hw_at_k : w[kstar]'hkW = altK1 :=
      branch_letter_eq_altK1 hchW.1 hIhat_ge2 hxlen hzEq hsfX2 hlast hkW hkZ hzC_ag hzC_diff
        hk1_1 hk1_2 hk1_eq haltK1_lt haltK1_eq hextK1
    have htakeK1 : ((x ++ x.take (Ihat - 1)).take k1).length = k1 := List.length_take_of_le (by omega)
    exact primitive_no_cf_forced hchW hprimC hprefLen (by simp [htakeK1]) (by simp [htakeK1]; omega)
      (by omega) (by omega) (fun pos hpos _ => by omega)
      (agree_pref_take_alt hzEq (by omega) hkW hkZ hk1_eq hzC_ag hw_at_k) hfc2
  rcases hj1_cases with hj1_lt_n | hj1_eq_m1
  · -- Subcase 2.1: `pref.length + j1 < n`!
    have hk1_eq : pref.length + k1 = kstar := by
      refine Classical.byContradiction fun hne => ?_
      exact branch_above_k1_impossible hchW.1 hIhat_ge2 hxlen hzEq hlast hkW hkZ hzC_ag hzC_diff
        hk1_1 (by omega) (fun hpj => by omega) hAbove
    clear hJ0 hAbove hfc2 hextK1 hextJ1
    exact hNoJ2InRange hk1_eq (by omega)
  · -- Subcase 2.2: `pref.length + j1 = m1`!
    by_cases h66 : 2 * Ihat - (2 * Ihat - 1 - j1) ≥ 66
    · -- `2 * Ihat - L6 ≥ 66` → `force_block_ge66_at_m1` at `bPos = j1` gives `False`!
      have htakeJ1 : ((x ++ x.take (Ihat - 1)).take j1).length = j1 := List.length_take_of_le (by omega)
      have hspJ1 : zC = (pref ++ (x ++ x.take (Ihat - 1)).take j1) ++ (x ++ x.take (Ihat - 1)).drop j1 := by
        rw [List.append_assoc, List.take_append_drop, ← hzEq]
      have hPVsp : pref ++ ((x ++ x.take (Ihat - 1)).take j1 ++ [altJ1]) =
                   (pref ++ (x ++ x.take (Ihat - 1)).take j1) ++ [altJ1] :=
        (List.append_assoc _ _ _).symm
      apply force_block_ge66_at_m1 (v := (x ++ x.take (Ihat - 1)).take j1 ++ [altJ1])
        hreg hbound hm1_ge hm1_lt hm1_w hfixC hzEq hlenX2 hIhat_39
        (by simp [htakeJ1]; omega) (by omega) (by simp [htakeJ1]) (by simp [htakeJ1])
        h66 hL6
      · intro j hj
        rw [List.getElem_append_left (as := (x ++ x.take (Ihat - 1)).take j1) (by omega), List.getElem_take]
      · have hL : (zC ++ [cC])[pref.length + j1]'(by simp; omega) = (x ++ x.take (Ihat - 1))[j1]'hj1_len := by
          rw [List.getElem_append_left (by omega)]
          exact getElem_append_right_eq hzEq _ hj1_len rfl
        have hR : (pref ++ ((x ++ x.take (Ihat - 1)).take j1 ++ [altJ1]))[pref.length + j1]'(by simp [htakeJ1]) = altJ1 :=
          getElem_append_singleton_last hPVsp (by simp [htakeJ1]) (by simp [htakeJ1])
        rw [hL, hR]; exact fun e => haltJ1_ne e.symm
      · intro j hj
        rw [hzC_ag j (by omega)]
        have h1 := getElem_append_left_eq hspJ1 (i := j) (j := j) (by omega) (by simp [htakeJ1]; omega) rfl
        have h2 := getElem_append_left_eq hPVsp (i := j) (j := j) (by simp [htakeJ1]; omega) (by simp [htakeJ1]; omega) rfl
        exact h1.trans h2.symm
      · have hL : (pref ++ ((x ++ x.take (Ihat - 1)).take j1 ++ [altJ1]))[m1]'(by simp [htakeJ1]; omega) = altJ1 :=
          getElem_append_singleton_last hPVsp (i := m1) (by simp [htakeJ1]; omega) (by simp [htakeJ1]; omega)
        rw [hL, hzC_ag m1 hm1_lt_k, getElem_append_right_eq hzEq _ hj1_len (by omega)]
        exact haltJ1_ne
      · exact hextJ1
    · -- `2 * Ihat - L6 < 66`: `pref.length < n`, `pref.length + k1 = kstar`, so `j2 > 12`, and `hJ0` gives `j0` in `[n, m1)`!
      have hpref_lt_n : pref.length < n :=
        primitive_start_lt_lo hchW hprimC hprefLen hzEq hkW hkZ hzC_ag (by omega) (by omega) (fun _ => by omega)
      have hk1_eq : pref.length + k1 = kstar := by
        refine Classical.byContradiction fun hne => ?_
        exact primitive_no_cf_on_x2 hchW hprimC hprefLen hzEq hkW hkZ hzC_ag hk1_1 (by omega)
          (by omega) (by omega) (by omega) (by omega) (haltK1_lt (by omega)) hextK1
      have hj2_ge : pref.length + k1 + 1 + f2.length ≥ n + 13 :=
        Classical.byContradiction fun hlt => hNoJ2InRange hk1_eq (by omega)
      have hj2_gt12 : k1 + 1 + f2.length > 12 := by omega
      rcases hJ0 (by omega) hj2_gt12 with ⟨j0, altJ0, hj0_len, hj0_1, hj0_lt, hL5, haltJ0_ne, hextJ0⟩
      exact primitive_no_cf_on_x2 hchW hprimC hprefLen hzEq hkW hkZ hzC_ag hj0_1 hj0_len
        (by omega) (by omega) (by omega) (by omega) haltJ0_ne hextJ0

/--
  **Theorem 1 of Shelton & Soni (Paper III [1982], p. 49) — Condition (4) with `(m₀ = 13, I₀ = 66)`:**
  Every regular chain of length `13` has a rooted fixing block of length at least `66`.
  Completely sorry-free and axiom-free, proved from `paperIII_universal_cert` /
  `paperIII_universal_cert40` (kernel-checked over all 347,656 words of `S(2..40)`)
  and `block_length_inequality`.
-/
theorem paperIII_theorem1_condition4 : Condition4 13 66 := by
  intro w n hreg
  refine Classical.byContradiction fun hno66 => ?_
  have hbound : ∀ I, RootedFixingBlock w n 13 I → I ≤ 65 := by
    intro I hrfb
    refine Classical.byContradiction fun hge => hno66 ⟨I, by omega, hrfb⟩
  have hchW : ChainNoCF w n (n + 13) := regularChain_to_chainNoCF hreg
  -- Pick a globally maximal rooted fixing block `B` in `[n, n + 13)`, rooted at `m1` with period `I ≤ 65`.
  rcases exists_maximal_rooted_in_range hreg (Nat.le_refl n) (by omega) (Nat.le_refl _) hbound with
    ⟨zB, bB, m1, I, hm1_ge, hm1_lt, _, hI_le65, hm1_w, hm1_zB, hzB_le, hzB_ag, hzB_diff, hfixB, hB_max⟩
  -- Let `S(i) := (i ≠ m1)`. Pick a PRIMITIVE fixing block `B̂` in `S`.
  let S : Nat → Prop := fun i => i ≠ m1
  have hSex : ∃ z c i I', RootedInChain w n (n + 13) S z c i I' := by
    by_cases h1 : n < m1
    · rcases chainNoCF_has_rooted_ge2 (P := S) hchW (Nat.le_refl n) (by omega) (by simp [S]; omega) with ⟨z, c, I', hr⟩
      exact ⟨z, c, n, I', hr⟩
    · rcases chainNoCF_has_rooted_ge2 (P := S) hchW (by omega : n ≤ n + 1) (by omega) (by simp [S]; omega) with ⟨z, c, I', hr⟩
      exact ⟨z, c, n + 1, I', hr⟩
  rcases exists_primitive_in_chain hSex with ⟨zC, cC, kstar, Ihat, hrootC, hprimC⟩
  have hIhat_leI : Ihat ≤ I := by
    rcases hrootC with ⟨hk_ge, hk_lt, _, _, hkW, hkZ, hzC_le, hzC_ag, hzC_diff, hfixC⟩
    exact hB_max zC cC kstar Ihat hk_ge hk_lt hkW hkZ hzC_le hzC_ag hzC_diff hfixC
  by_cases hCase1 : kstar < m1
  · exact paperIII_case1 hreg hbound hm1_ge hm1_lt hI_le65 hm1_w hm1_zB hzB_le hzB_ag hfixB
      hrootC hprimC hIhat_leI hCase1
  · have hm1_lt_k : m1 < kstar := by
      have hne : kstar ≠ m1 := hrootC.2.2.1
      omega
    have hIhat_39 : Ihat ≤ 39 :=
      paperIII_case2_bound39 hreg hm1_ge hm1_lt hI_le65 hm1_w hm1_zB hzB_le hzB_ag hzB_diff hfixB
        hrootC hprimC hIhat_leI hm1_lt_k
    exact paperIII_case2 hreg hbound hm1_ge hm1_lt hm1_w hrootC hprimC hm1_lt_k hIhat_39

theorem shelton_soni_extendability_bound :
    ∀ u : List (Fin 3), ExtendableBy u (sheltonSoniBound u.length) → InfinitelyExtendable u :=
  paperII_theorems234_extendability paperIII_theorem1_condition4

/--
  **Final Computable Function `Nat → Fin 3` for OEIS A085794:**
  Total, computable, and using zero custom axioms.
-/
def a085794Computable : Nat → Fin 3 :=
  a085794ComputableOfBound sheltonSoniBound shelton_soni_extendability_bound

/--
  **Final Target Theorem:**
  The computable function `a085794Computable : Nat → Fin 3` satisfies `IsA085794`.
-/
theorem a085794Computable_is_A085794 : IsA085794 a085794Computable :=
  a085794ComputableOfBound_is_A085794 sheltonSoniBound shelton_soni_extendability_bound


end A085794
