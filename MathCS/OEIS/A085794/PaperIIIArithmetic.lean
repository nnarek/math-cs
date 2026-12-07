import MathCS.OEIS.A085794.Finite

namespace A085794

/-! ### 11. Paper III Theorem 1 Arithmetic Corollaries (Proved from Block Length Inequality) -/

/-- Paper III, p. 49, Case 1 (first bound): if `I ≤ 65`, `I ≥ Ihat`, and both distances `≤ 13`,
    then `block_length_inequality` forces `Ihat ≤ 39`. -/
theorem paperIII_case1_hat_le_39
    {u₁ u₂ : List (Fin 3)} {b₁ b₂ : Fin 3} {k I Ihat : Nat}
    (hk₁ : k ≤ u₁.length) (hk₂ : k ≤ u₂.length)
    (hagree : ∀ j (hj : j < k), u₁[j]'(by omega) = u₂[j]'(by omega))
    (hdiff : (u₁ ++ [b₁])[k]'(by simp; omega) ≠ (u₂ ++ [b₂])[k]'(by simp; omega))
    (hfix₁ : FixesLetter u₁ b₁ I)
    (hfix₂ : FixesLetter u₂ b₂ Ihat)
    (hI : I ≤ 65) (hge : Ihat ≤ I)
    (hd₁ : u₁.length - k ≤ 13) (hd₂ : u₂.length - k ≤ 13) :
    Ihat ≤ 39 := by
  by_cases hsmall : Ihat ≤ 13
  · omega
  · have hbli := block_length_inequality hk₁ hk₂ hagree hdiff hfix₁ hfix₂ (by omega)
    dsimp only at hbli
    omega

/-- Paper III, p. 49, Case 1 (improved bound): once Table 2 gives `u₂.length - k ≤ 6`
    and `u₁.length - k ≤ 13`, `I ≤ 65` forces `Ihat ≤ 35`. -/
theorem paperIII_case1_hat_le_35
    {u₁ u₂ : List (Fin 3)} {b₁ b₂ : Fin 3} {k I Ihat : Nat}
    (hk₁ : k ≤ u₁.length) (hk₂ : k ≤ u₂.length)
    (hagree : ∀ j (hj : j < k), u₁[j]'(by omega) = u₂[j]'(by omega))
    (hdiff : (u₁ ++ [b₁])[k]'(by simp; omega) ≠ (u₂ ++ [b₂])[k]'(by simp; omega))
    (hfix₁ : FixesLetter u₁ b₁ I)
    (hfix₂ : FixesLetter u₂ b₂ Ihat)
    (hI : I ≤ 65) (hge : Ihat ≤ I)
    (hd₁ : u₁.length - k ≤ 13) (hd₂ : u₂.length - k ≤ 6) :
    Ihat ≤ 35 := by
  by_cases hsmall : Ihat ≤ 6
  · omega
  · by_cases hI13 : I ≤ 13
    · omega
    · have hd : min (I - (u₁.length - k)) (Ihat - (u₂.length - k)) > 0 := by omega
      have hbli := block_length_inequality hk₁ hk₂ hagree hdiff hfix₁ hfix₂ hd
      dsimp only at hbli
      omega

/-- Paper III, p. 50, Case 1b (eq. 3): if `Itilde ≤ Ihat ≤ 35` and `d₁, d₂ ≤ 25`,
    then `Itilde ≤ (Ihat + 25) / 2 ≤ 30`. -/
theorem paperIII_case1b_tilde_le_30
    {u₁ u₂ : List (Fin 3)} {b₁ b₂ : Fin 3} {k Ihat Itilde : Nat}
    (hk₁ : k ≤ u₁.length) (hk₂ : k ≤ u₂.length)
    (hagree : ∀ j (hj : j < k), u₁[j]'(by omega) = u₂[j]'(by omega))
    (hdiff : (u₁ ++ [b₁])[k]'(by simp; omega) ≠ (u₂ ++ [b₂])[k]'(by simp; omega))
    (hfix₁ : FixesLetter u₁ b₁ Ihat)
    (hfix₂ : FixesLetter u₂ b₂ Itilde)
    (hhat : Ihat ≤ 35) (hle : Itilde ≤ Ihat)
    (hd₁ : u₁.length - k ≤ 25) (hd₂ : u₂.length - k ≤ 25) :
    Itilde ≤ 30 := by
  by_cases hsmall : Itilde ≤ 25
  · omega
  · have hbli := block_length_inequality hk₁ hk₂ hagree hdiff hfix₁ hfix₂ (by omega)
    dsimp only at hbli
    omega

/-- Paper III, p. 50, Case 1b (final contradiction): if `Ihat ≤ Itilde ≤ 30`, `Ihat ≥ 23`,
    `u₁.length - k ≤ 6`, and `u₂.length - k ≤ 13`, then `block_length_inequality`
    forces `Itilde ≥ 2 * Ihat - 6 ≥ 40`, contradiction. -/
theorem paperIII_case1b_contra
    {u₁ u₂ : List (Fin 3)} {b₁ b₂ : Fin 3} {k Ihat Itilde : Nat}
    (hk₁ : k ≤ u₁.length) (hk₂ : k ≤ u₂.length)
    (hagree : ∀ j (hj : j < k), u₁[j]'(by omega) = u₂[j]'(by omega))
    (hdiff : (u₁ ++ [b₁])[k]'(by simp; omega) ≠ (u₂ ++ [b₂])[k]'(by simp; omega))
    (hfix₁ : FixesLetter u₁ b₁ Ihat)
    (hfix₂ : FixesLetter u₂ b₂ Itilde)
    (hhat : 23 ≤ Ihat) (hle : Ihat ≤ Itilde) (htilde : Itilde ≤ 30)
    (hd₁ : u₁.length - k ≤ 6) (hd₂ : u₂.length - k ≤ 13) :
    False := by
  have hbli := block_length_inequality hk₁ hk₂ hagree hdiff hfix₁ hfix₂ (by omega)
  dsimp only at hbli
  omega

/-! ### 12. Paper III Definitions, Condition (4), and `n + K * n^(2/3)` Extendability Bound -/

/--
  **Conditionally Free (CF) symbol (Paper III, Section 2, p. 45):**
  At prefix `v` (of length `n - 1`), the symbol `a` is `m`-conditionally free if both
  `v ++ [a]` and at least one sibling `v ++ [a']` (`a' ≠ a`) extend by `m` letters.
  (In Paper III, `m = 13`.)
-/
def ConditionallyFree (v : List (Fin 3)) (a : Fin 3) (m : Nat) : Prop :=
  ExtendableBy (v ++ [a]) m ∧ ∃ a' : Fin 3, a' ≠ a ∧ ExtendableBy (v ++ [a']) m

/--
  **Regular Chain of length `L` (Paper III, Section 2, p. 45):**
  A core `w[n .. n + L)` inside a finite square-free word `w` such that no symbol on the
  core is `L`-conditionally free (every sibling branch off the core has depth `< L`).
-/
def RegularChain (w : List (Fin 3)) (n L : Nat) : Prop :=
  FinSquareFree w ∧
  ∃ (_hlen : n + L ≤ w.length),
  ∀ i (hi : n ≤ i ∧ i < n + L),
    ∀ a' : Fin 3, a' ≠ w[i]'(by omega) → ¬ ExtendableBy (w.take i ++ [a']) L

/--
  **Fixing block rooted in a chain `w[n .. n + L)` (Paper III, p. 45 & p. 49):**
  A finite square-free word `z` either lying on the core (`z = w.take i` for `n ≤ i < n + L`)
  or branching off the core at some `i ∈ [n, n + L)` into a finite cul-de-sac of depth `≤ L`,
  such that some letter `b` is `L`-fixed at `z` by a fixing block of length `I`.
-/
def RootedFixingBlock (w : List (Fin 3)) (n L I : Nat) : Prop :=
  ∃ (z : List (Fin 3)) (b : Fin 3) (i : Nat),
    n ≤ i ∧ i < n + L ∧
    ∃ (_hiw : i < w.length) (_hiz : i ≤ z.length),
    z.length ≤ i + L ∧
    (∀ j (hj : j < i), w[j]'(by omega) = z[j]'(by omega)) ∧
    (z ++ [b])[i]'(by simp; omega) ≠ w[i]'(by omega) ∧
    FixesLetter z b I

/--
  **Condition (4) of Shelton (Paper II [6]) with parameters `(m₀, I₀)`:**
  Every regular chain of length `m₀` has a rooted fixing block of length at least `I₀`.
  Paper III proves `Condition4 13 66` (so `α₀ = 66 / 13 > 5`).
-/
def Condition4 (m₀ I₀ : Nat) : Prop :=
  ∀ (w : List (Fin 3)) (n : Nat),
    RegularChain w n m₀ → ∃ I ≥ I₀, RootedFixingBlock w n m₀ I


/-! ### 13. Shelton Paper II (1981): Corollary to Theorem 1, Lemma 1, Lemma 3, Theorem 2, Corollaries 1–2 -/

/--
  **One-Step Doubling from the Block Length Inequality (Paper II, p. 3):**
  If `I₁ ≤ I₂`, `u₁.length - k < I₁`, and `u₂.length - k < I₁`, then
  `2 * I₁ ≤ I₂ + (u₁.length - k)`.
-/
theorem bli_step
    {u₁ u₂ : List (Fin 3)} {b₁ b₂ : Fin 3} {k I₁ I₂ : Nat}
    (hk₁ : k ≤ u₁.length) (hk₂ : k ≤ u₂.length)
    (hagree : ∀ j (hj : j < k), u₁[j]'(by omega) = u₂[j]'(by omega))
    (hdiff : (u₁ ++ [b₁])[k]'(by simp; omega) ≠ (u₂ ++ [b₂])[k]'(by simp; omega))
    (hfix₁ : FixesLetter u₁ b₁ I₁)
    (hfix₂ : FixesLetter u₂ b₂ I₂)
    (hle : I₁ ≤ I₂)
    (hd₁ : u₁.length - k < I₁)
    (hd₂ : u₂.length - k < I₁) :
    2 * I₁ ≤ I₂ + (u₁.length - k) := by
  have hbli := block_length_inequality hk₁ hk₂ hagree hdiff hfix₁ hfix₂ (by omega)
  dsimp only at hbli
  omega

/-- **Corollary to Theorem 1 (Paper II, p. 3) for `r = 4` (used in Lemma 4, Case 1):** -/
theorem bli_chain_4 {I₁ I₂ I₃ I₄ d₁ d₂ d₃ : Nat}
    (h12 : 2 * I₁ ≤ I₂ + d₁)
    (h23 : 2 * I₂ ≤ I₃ + d₂)
    (h34 : 2 * I₃ ≤ I₄ + d₃) :
    8 * I₁ ≤ I₄ + 4 * d₁ + 2 * d₂ + d₃ := by
  omega

/-- **Corollary to Theorem 1 (Paper II, p. 3) for `r = 5` (used in Lemma 3 & Lemma 4, Cases 2–4):** -/
theorem bli_chain_5 {I₁ I₂ I₃ I₄ I₅ d₁ d₂ d₃ d₄ : Nat}
    (h12 : 2 * I₁ ≤ I₂ + d₁)
    (h23 : 2 * I₂ ≤ I₃ + d₂)
    (h34 : 2 * I₃ ≤ I₄ + d₃)
    (h45 : 2 * I₄ ≤ I₅ + d₄) :
    16 * I₁ ≤ I₅ + 8 * d₁ + 4 * d₂ + 2 * d₃ + d₄ := by
  omega

/-- **Corollary to Theorem 1 (Paper II, p. 3) for `r = 7` (used in Lemma 4, Case 5):** -/
theorem bli_chain_7 {I₁ I₂ I₃ I₄ I₅ I₆ I₇ d₁ d₂ d₃ d₄ d₅ d₆ : Nat}
    (h12 : 2 * I₁ ≤ I₂ + d₁)
    (h23 : 2 * I₂ ≤ I₃ + d₂)
    (h34 : 2 * I₃ ≤ I₄ + d₃)
    (h45 : 2 * I₄ ≤ I₅ + d₄)
    (h56 : 2 * I₅ ≤ I₆ + d₅)
    (h67 : 2 * I₆ ≤ I₇ + d₆) :
    64 * I₁ ≤ I₇ + 32 * d₁ + 16 * d₂ + 8 * d₃ + 4 * d₄ + 2 * d₅ + d₆ := by
  omega

/-- **Paper II, Lemma 3 (p. 5) arithmetic bound:** 5 `α`-fixed symbols within distance `4m`
    yield `I₅ ≥ 16 * I - 60 * m ≥ 8 * I - 20 * m` whenever `I > 5 * m`. -/
theorem paperII_lemma3_arith {m I I₁ I₂ I₃ I₄ I₅ d₁ d₂ d₃ d₄ : Nat}
    (hI : I > 5 * m) (hI1 : I ≤ I₁)
    (h12 : 2 * I₁ ≤ I₂ + d₁) (h23 : 2 * I₂ ≤ I₃ + d₂)
    (h34 : 2 * I₃ ≤ I₄ + d₃) (h45 : 2 * I₄ ≤ I₅ + d₄)
    (hd1 : d₁ ≤ 4 * m) (hd2 : d₂ ≤ 4 * m) (hd3 : d₃ ≤ 4 * m) (hd4 : d₄ ≤ 4 * m) :
    I₅ ≥ 8 * I - 20 * m := by
  have h5 := bli_chain_5 h12 h23 h34 h45
  omega

/-- **Paper II, Lemma 4, Case 1 (p. 6) arithmetic bound:** `4 d₁ + 2 d₂ + d₃ ≤ 20 m`. -/
theorem paperII_lemma4_case1_arith {m I I₁ I₂ I₃ I₄ d₁ d₂ d₃ : Nat}
    (hI1 : I ≤ I₁)
    (h12 : 2 * I₁ ≤ I₂ + d₁) (h23 : 2 * I₂ ≤ I₃ + d₂) (h34 : 2 * I₃ ≤ I₄ + d₃)
    (hsum : 4 * d₁ + 2 * d₂ + d₃ ≤ 20 * m) :
    I₄ ≥ 8 * I - 20 * m := by
  have h4 := bli_chain_4 h12 h23 h34
  omega

/-- **Paper II, Lemma 4, Cases 2–4 (pp. 8–9) arithmetic bound:** `8 d₁ + 4 d₂ + 2 d₃ + d₄ ≤ 58 m`. -/
theorem paperII_lemma4_cases234_arith {m I I₁ I₂ I₃ I₄ I₅ d₁ d₂ d₃ d₄ : Nat}
    (hI : I > 5 * m) (hI1 : I ≤ I₁)
    (h12 : 2 * I₁ ≤ I₂ + d₁) (h23 : 2 * I₂ ≤ I₃ + d₂)
    (h34 : 2 * I₃ ≤ I₄ + d₃) (h45 : 2 * I₄ ≤ I₅ + d₄)
    (hsum : 8 * d₁ + 4 * d₂ + 2 * d₃ + d₄ ≤ 58 * m) :
    I₅ ≥ 8 * I - 20 * m := by
  have h5 := bli_chain_5 h12 h23 h34 h45
  omega

/-- **Paper II, Lemma 4, Case 5 (p. 10) arithmetic bound:** `32 d₁ + ... + d₆ ≤ 276 m`. -/
theorem paperII_lemma4_case5_arith {m I I₁ I₂ I₃ I₄ I₅ I₆ I₇ d₁ d₂ d₃ d₄ d₅ d₆ : Nat}
    (hI : I > 5 * m) (hI1 : I ≤ I₁)
    (h12 : 2 * I₁ ≤ I₂ + d₁) (h23 : 2 * I₂ ≤ I₃ + d₂) (h34 : 2 * I₃ ≤ I₄ + d₃)
    (h45 : 2 * I₄ ≤ I₅ + d₄) (h56 : 2 * I₅ ≤ I₆ + d₅) (h67 : 2 * I₆ ≤ I₇ + d₆)
    (hsum : 32 * d₁ + 16 * d₂ + 8 * d₃ + 4 * d₄ + 2 * d₅ + d₆ ≤ 276 * m) :
    I₇ ≥ 8 * I - 20 * m := by
  have h7 := bli_chain_7 h12 h23 h34 h45 h56 h67
  omega


/-! ### 14. Maximal Extensions, Paper II Lemma 1, Integer Cube Root & Main Extendability Proof -/

/-- If `v` extends `u` by `k` letters and `ExtendableBy v d`, then `ExtendableBy u (k + d)`. -/
theorem extendableBy_of_prefix_extension :
    ∀ (k d : Nat) (u v : List (Fin 3)) (_hlen : v.length = u.length + k),
      (∀ j (hj : j < u.length), v[j]'(by omega) = u[j]'hj) →
      ExtendableBy v d →
      ExtendableBy u (k + d) := by
  intro k
  induction k with
  | zero =>
    intro d u v hlen hagree hext
    have heq : v = u := by
      apply List.ext_getElem (by omega)
      intro j h1 h2
      exact hagree j h2
    subst heq
    simpa using hext
  | succ k ih =>
    intro d u v hlen hagree hext
    let c : Fin 3 := v[u.length]'(by omega)
    have hlen' : v.length = (u ++ [c]).length + k := by simp; omega
    have hagree' : ∀ j (hj : j < (u ++ [c]).length), v[j]'(by omega) = (u ++ [c])[j]'hj := by
      intro j hj
      by_cases hlt : j < u.length
      · rw [List.getElem_append_left hlt]
        exact hagree j hlt
      · have hjeq : j = u.length := by simp at hj; omega
        subst hjeq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp [c]
    have hext' : ExtendableBy (u ++ [c]) (k + d) := ih d (u ++ [c]) v hlen' hagree' hext
    have hsum : k + 1 + d = (k + d) + 1 := by omega
    rw [hsum]
    match hc : c with
    | ⟨0, _⟩ => left; rw [hc] at hext'; exact hext'
    | ⟨1, _⟩ => right; left; rw [hc] at hext'; exact hext'
    | ⟨2, _⟩ => right; right; rw [hc] at hext'; exact hext'

/-- Extract a concrete square-free extension `w` of length `u.length + L` from `ExtendableBy u L`. -/
theorem extendableBy_witness :
    ∀ (L : Nat) (u : List (Fin 3)),
      ExtendableBy u L →
      ∃ w : List (Fin 3),
        FinSquareFree w ∧
        ∃ (_hwl : w.length = u.length + L),
        ∀ j (hj : j < u.length), w[j]'(by omega) = u[j]'hj := by
  intro L
  induction L with
  | zero =>
    intro u hu
    exact ⟨u, hu, by omega, fun _ _ => rfl⟩
  | succ L ih =>
    intro u hu
    have step : ∀ c : Fin 3, ExtendableBy (u ++ [c]) L →
        ∃ w : List (Fin 3), FinSquareFree w ∧ ∃ (_hwl : w.length = u.length + (L + 1)),
          ∀ j (hj : j < u.length), w[j]'(by omega) = u[j]'hj := by
      intro c hc
      rcases ih (u ++ [c]) hc with ⟨w, hwsf, hwlen, hwag⟩
      refine ⟨w, hwsf, by simp at hwlen; omega, fun j hj => ?_⟩
      have h1 := hwag j (by simp; omega)
      rw [List.getElem_append_left hj] at h1
      exact h1
    rcases hu with h0 | h1 | h2
    · exact step ⟨0, by decide⟩ h0
    · exact step ⟨1, by decide⟩ h1
    · exact step ⟨2, by decide⟩ h2

/-- Every finite dead end has a maximal extension depth `L` (`ExtendableBy u L ∧ ¬ ExtendableBy u (L + 1)`). -/
theorem exists_maximal_extension_depth :
    ∀ (D : Nat) (u : List (Fin 3)),
      ExtendableBy u 0 → ¬ ExtendableBy u D →
      ∃ L, ExtendableBy u L ∧ ¬ ExtendableBy u (L + 1) := by
  intro D
  induction D with
  | zero =>
    intro u h0 hno
    exact False.elim (hno h0)
  | succ D ih =>
    intro u h0 hno
    by_cases hD : ExtendableBy u D
    · exact ⟨D, hD, hno⟩
    · exact ih u h0 hD

/--
  **Shelton Paper II, Lemma 1 (p. 4 — Proved in Full):**
  If `w` is a maximal square-free extension of `u` (length `u.length + L`, with
  `¬ ExtendableBy u (L + 1)`), then for every `Lstar ≤ L`, the suffix of `w` of
  length `Lstar` is a regular chain of length `Lstar`.
-/
theorem maximal_extension_suffix_regularChain
    {u w : List (Fin 3)} {L Lstar : Nat}
    (hwsf : FinSquareFree w)
    (hwlen : w.length = u.length + L)
    (hwag : ∀ j (hj : j < u.length), w[j]'(by omega) = u[j]'hj)
    (hmax : ¬ ExtendableBy u (L + 1))
    (hLstar : Lstar ≤ L) :
    RegularChain w (u.length + L - Lstar) Lstar := by
  refine ⟨hwsf, by omega, ?_⟩
  intro i hi a' _ hext
  have hlen_v : (w.take i ++ [a']).length = u.length + (i + 1 - u.length) := by
    rw [List.length_append, List.length_take_of_le (by omega), List.length_singleton]
    omega
  have hag_v : ∀ j (hj : j < u.length),
      (w.take i ++ [a'])[j]'(by omega) = u[j]'hj := by
    intro j hj
    have hlt_take : j < (w.take i).length := by
      rw [List.length_take_of_le (by omega)]; omega
    rw [List.getElem_append_left hlt_take, List.getElem_take]
    exact hwag j hj
  have hu_ext : ExtendableBy u ((i + 1 - u.length) + Lstar) :=
    extendableBy_of_prefix_extension (i + 1 - u.length) Lstar u (w.take i ++ [a']) hlen_v hag_v hext
  exact hmax (extendableBy_mono (L + 1) ((i + 1 - u.length) + Lstar) u (by omega) hu_ext)




end A085794
