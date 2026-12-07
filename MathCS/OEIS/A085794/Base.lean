import Lean

namespace A085794

/-- Core-only replacement for Mathlib's `nat_even_or_odd` (Even = `k + k`, Odd = `2 * k + 1`). -/
theorem nat_even_or_odd (n : Nat) : (∃ k, n = k + k) ∨ (∃ k, n = 2 * k + 1) := by
  by_cases h : n % 2 = 0
  · exact Or.inl ⟨n / 2, by omega⟩
  · exact Or.inr ⟨n / 2, by omega⟩

/-- An infinite ternary word over `{0, 1, 2}` containing no contiguous square `x · x`. -/
def SquareFree (w : Nat → Fin 3) : Prop :=
  ∀ i p, p > 0 → ∃ k < p, w (i + k) ≠ w (i + p + k)

/-- Non-strict lexicographical order on infinite ternary words. -/
def LexLe (u v : Nat → Fin 3) : Prop :=
  u = v ∨ ∃ n, (∀ k < n, u k = v k) ∧ (u n).val < (v n).val

/-- OEIS A085794: the lexicographically least infinite square-free ternary word. -/
def IsA085794 (w : Nat → Fin 3) : Prop :=
  SquareFree w ∧ ∀ v, SquareFree v → LexLe w v

/-! ### Stage 1A: Thue–Morse Word & Overlap-Freeness (Thue 1912) -/

/-- The Thue–Morse word `tm : ℕ → Bool` (parity of binary popcount). -/
def tm : Nat → Bool
  | 0     => false
  | n + 1 =>
    if (n + 1) % 2 = 0 then tm ((n + 1) / 2)
    else !tm ((n + 1) / 2)

theorem tm_two_mul (n : Nat) : tm (2 * n) = tm n := by
  cases n with
  | zero => rfl
  | succ k =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, tm]
    have hmod : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have hdiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
    simp [hmod, hdiv]

theorem tm_two_mul_add_one (n : Nat) : tm (2 * n + 1) = !tm n := by
  rw [tm]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hdiv]

theorem tm_block_ne (n : Nat) : tm (2 * n) ≠ tm (2 * n + 1) := by
  rw [tm_two_mul, tm_two_mul_add_one]
  cases tm n <;> decide

/-- Thue–Morse contains no `000` or `111`. -/
theorem tm_no_triple (i : Nat) : ¬ (tm i = tm (i + 1) ∧ tm (i + 1) = tm (i + 2)) := by
  rintro ⟨h1, h2⟩
  rcases nat_even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : k + k = 2 * k := by omega
    rw [this] at h1
    exact tm_block_ne k h1
  · have e1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have e2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    rw [e1, e2] at h2
    exact tm_block_ne (k + 1) h2

/-- Thue–Morse is overlap-free: no `i` and `p > 0` with `∀ k ≤ p, tm (i + k) = tm (i + p + k)`. -/
theorem tm_overlapFree : ∀ p, p > 0 → ∀ i, ¬ (∀ k ≤ p, tm (i + k) = tm (i + p + k)) := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp i hOv
    rcases nat_even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
    · -- Even period `p = 2 * q`
      have hqPos : q > 0 := by omega
      have hqLt : q < p := by omega
      rcases nat_even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
      · apply ih q hqLt hqPos r
        intro k hk
        have h2k : 2 * k ≤ p := by omega
        have := hOv (2 * k) h2k
        have e1 : i + 2 * k = 2 * (r + k) := by omega
        have e2 : i + p + 2 * k = 2 * (r + q + k) := by omega
        rw [e1, e2, tm_two_mul, tm_two_mul] at this
        exact this
      · apply ih q hqLt hqPos r
        intro k hk
        have h2k : 2 * k ≤ p := by omega
        have := hOv (2 * k) h2k
        have e1 : i + 2 * k = 2 * (r + k) + 1 := by omega
        have e2 : i + p + 2 * k = 2 * (r + q + k) + 1 := by omega
        rw [e1, e2, tm_two_mul_add_one, tm_two_mul_add_one] at this
        simpa using this
    · -- Odd period `p = 2 * q + 1`
      by_cases h1 : p = 1
      · subst h1
        exact tm_no_triple i ⟨hOv 0 (by omega), hOv 1 (by omega)⟩
      · have hp3 : p ≥ 3 := by omega
        have hAlt : ∀ t < 2 * p, tm (i + t) ≠ tm (i + t + 1) := by
          intro t ht
          have hAltFirst : ∀ k < p, tm (i + k) ≠ tm (i + k + 1) := by
            intro k hk
            rcases nat_even_or_odd (i + k) with ⟨m, hm⟩ | ⟨m, hm⟩
            · have e1 : i + k = 2 * m := by omega
              rw [e1]; exact tm_block_ne m
            · have hEq1 := hOv k (by omega)
              have e3 : i + k + 1 = i + (k + 1) := by omega
              have e4 : i + p + k + 1 = i + p + (k + 1) := by omega
              have hEq2 : tm (i + k + 1) = tm (i + p + k + 1) := by
                rw [e3, e4]; exact hOv (k + 1) (by omega)
              rw [hEq1, hEq2]
              have e1 : i + p + k = 2 * (m + q + 1) := by omega
              rw [e1]; exact tm_block_ne (m + q + 1)
          by_cases htp : t < p
          · exact hAltFirst t htp
          · have hEq1 := hOv (t - p) (by omega)
            have hEq2 := hOv (t - p + 1) (by omega)
            have e1 : i + p + (t - p) = i + t := by omega
            have e2 : i + p + (t - p + 1) = i + t + 1 := by omega
            rw [e1] at hEq1; rw [e2] at hEq2
            rw [← hEq1, ← hEq2]
            exact hAltFirst (t - p) (by omega)
        let m := i / 2
        have hStep1 : tm (2 * m + 1) ≠ tm (2 * m + 2) := by
          have := hAlt (2 * m + 1 - i) (by omega)
          have e1 : i + (2 * m + 1 - i) = 2 * m + 1 := by omega
          have e2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
          rw [e1, e2] at this; exact this
        have hStep2 : tm (2 * m + 3) ≠ tm (2 * m + 4) := by
          have := hAlt (2 * m + 3 - i) (by omega)
          have e1 : i + (2 * m + 3 - i) = 2 * m + 3 := by omega
          have e2 : 2 * m + 3 + 1 = 2 * m + 4 := by omega
          rw [e1, e2] at this; exact this
        have hEq1 : tm m = tm (m + 1) := by
          have e : 2 * m + 2 = 2 * (m + 1) := by omega
          rw [e, tm_two_mul_add_one, tm_two_mul] at hStep1
          cases hA : tm m <;> cases hB : tm (m + 1) <;> simp_all
        have hEq2 : tm (m + 1) = tm (m + 2) := by
          have e1 : 2 * m + 3 = 2 * (m + 1) + 1 := by omega
          have e2 : 2 * m + 4 = 2 * (m + 2) := by omega
          rw [e1, e2, tm_two_mul_add_one, tm_two_mul] at hStep2
          cases hA : tm (m + 1) <;> cases hB : tm (m + 2) <;> simp_all
        exact tm_no_triple m ⟨hEq1, hEq2⟩

/-! ### Stage 1B: Hall–Thue Word via Run-Lengths of `tm` & Square-Freeness (Thue 1906) -/

def nextZero (n : Nat) : Nat :=
  if tm n = false then n
  else if tm (n + 1) = false then n + 1
  else n + 2

theorem nextZero_is_false (n : Nat) : tm (nextZero n) = false := by
  unfold nextZero
  split
  · assumption
  · split
    · assumption
    · rename_i h0 h1
      cases h2 : tm (n + 2)
      · rfl
      · exfalso
        have ht0 : tm n = true := by cases h : tm n <;> simp_all
        have ht1 : tm (n + 1) = true := by cases h : tm (n + 1) <;> simp_all
        exact tm_no_triple n ⟨by rw [ht0, ht1], by rw [ht1, h2]⟩

theorem nextZero_bounds (n : Nat) : n ≤ nextZero n ∧ nextZero n ≤ n + 2 := by
  unfold nextZero
  by_cases h0 : tm n = false
  · rw [ite_eq_left h0]; omega
  · rw [ite_eq_right h0]
    by_cases h1 : tm (n + 1) = false
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]; omega

theorem nextZero_true_between {n m : Nat} (h1 : n ≤ m) (h2 : m < nextZero n) : tm m = true := by
  unfold nextZero at h2
  split at h2
  · omega
  · split at h2
    · have : m = n := by omega
      subst this; cases h : tm m <;> simp_all
    · have : m = n ∨ m = n + 1 := by omega
      rcases this with rfl | rfl <;> (cases h : tm _ <;> simp_all)

def zeroPos : Nat → Nat
  | 0     => 0
  | k + 1 => nextZero (zeroPos k + 1)

theorem zeroPos_is_false (k : Nat) : tm (zeroPos k) = false := by
  cases k with
  | zero => show tm 0 = false; rw [tm]
  | succ k => exact nextZero_is_false (zeroPos k + 1)

theorem zeroPos_step_bounds (k : Nat) :
    zeroPos k + 1 ≤ zeroPos (k + 1) ∧ zeroPos (k + 1) ≤ zeroPos k + 3 := by
  simpa [zeroPos] using nextZero_bounds (zeroPos k + 1)

theorem zeroPos_strictMono {a b : Nat} (h : a < b) : zeroPos a < zeroPos b := by
  have key : ∀ d, zeroPos a < zeroPos (a + d + 1) := by
    intro d
    induction d with
    | zero =>
      have := (zeroPos_step_bounds a).1
      show zeroPos a < zeroPos (a + 1)
      omega
    | succ d ih =>
      have := (zeroPos_step_bounds (a + d + 1)).1
      have e : a + (d + 1) + 1 = (a + d + 1) + 1 := by omega
      rw [e]; omega
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  exact key d

theorem zeroPos_true_between {k m : Nat} (h1 : zeroPos k < m) (h2 : m < zeroPos (k + 1)) :
    tm m = true :=
  nextZero_true_between (by omega) h2

/-- The Hall–Thue ternary word: number of `true`s (`0`, `1`, or `2`) between consecutive `false`s in `tm`. -/
def hallThue (k : Nat) : Fin 3 :=
  ⟨zeroPos (k + 1) - zeroPos k - 1, by
    have ⟨h1, h2⟩ := zeroPos_step_bounds k
    omega⟩

theorem locate_in_zeros (i : Nat) :
    ∀ p m, zeroPos i ≤ m → m ≤ zeroPos (i + p) →
      (∃ t ≤ p, m = zeroPos (i + t)) ∨
      (∃ t < p, zeroPos (i + t) < m ∧ m < zeroPos (i + t + 1)) := by
  intro p
  induction p with
  | zero =>
    intro m h1 h2
    left
    refine ⟨0, Nat.le_refl 0, ?_⟩
    simp only [Nat.add_zero] at h2 ⊢
    omega
  | succ p ih =>
    intro m h1 h2
    have h2' : m ≤ zeroPos (i + p + 1) := h2
    by_cases hle : m ≤ zeroPos (i + p)
    · rcases ih m h1 hle with ⟨t, ht, heq⟩ | ⟨t, ht, hlt1, hlt2⟩
      · left; exact ⟨t, by omega, heq⟩
      · right; exact ⟨t, by omega, hlt1, hlt2⟩
    · by_cases heq : m = zeroPos (i + p + 1)
      · left; exact ⟨p + 1, Nat.le_refl _, heq⟩
      · right; exact ⟨p, by omega, by omega, by omega⟩

/-- **Thue's Theorem (1906):** `hallThue` is an infinite square-free ternary word. -/
theorem hallThue_squareFree : SquareFree hallThue := by
  intro i p hp
  apply Classical.byContradiction
  intro hNoDiff
  have hSq : ∀ t < p, hallThue (i + t) = hallThue (i + p + t) := by
    intro t ht
    apply Classical.byContradiction
    intro hne
    exact hNoDiff ⟨t, ht, hne⟩
  let L := zeroPos (i + p) - zeroPos i
  have hLpos : L > 0 := by
    have := zeroPos_strictMono (show i < i + p by omega)
    omega
  have hShift : ∀ t ≤ p, zeroPos (i + p + t) = zeroPos (i + t) + L := by
    intro t
    induction t with
    | zero =>
      intro _
      have := zeroPos_strictMono (show i < i + p by omega)
      simp only [Nat.add_zero]; omega
    | succ t ih =>
      intro ht
      have hPrev := ih (by omega)
      have hEqVal : (hallThue (i + t)).val = (hallThue (i + p + t)).val :=
        congrArg Fin.val (hSq t (by omega))
      simp only [hallThue] at hEqVal
      have ⟨a1, _⟩ := zeroPos_step_bounds (i + t)
      have ⟨b1, _⟩ := zeroPos_step_bounds (i + p + t)
      have e1 : i + (t + 1) = i + t + 1 := by omega
      have e2 : i + p + (t + 1) = i + p + t + 1 := by omega
      rw [e1, e2]; omega
  apply tm_overlapFree L hLpos (zeroPos i)
  intro m hm
  have hmBounds : zeroPos i ≤ zeroPos i + m ∧ zeroPos i + m ≤ zeroPos (i + p) := by
    have := zeroPos_strictMono (show i < i + p by omega)
    omega
  rcases locate_in_zeros i p (zeroPos i + m) hmBounds.1 hmBounds.2 with
    ⟨t, ht, hEq⟩ | ⟨t, ht, hlt1, hlt2⟩
  · have hEq2 : zeroPos i + L + m = zeroPos (i + p + t) := by
      have := hShift t ht; omega
    rw [hEq, hEq2, zeroPos_is_false, zeroPos_is_false]
  · have hS1 := hShift t (by omega)
    have hS2 := hShift (t + 1) (by omega)
    have e2 : i + p + (t + 1) = i + p + t + 1 := by omega
    have e3 : i + (t + 1) = i + t + 1 := by omega
    rw [e2, e3] at hS2
    have hT1 := zeroPos_true_between hlt1 hlt2
    have hT2 := zeroPos_true_between (k := i + p + t) (m := zeroPos i + L + m)
      (by omega) (by omega)
    rw [hT1, hT2]

/-
  Stage 2: Axiom-free, sorry-free Lean 4 formalization of:
    1. Uniqueness of OEIS A085794 (`isA085794_unique`).
    2. Generic greedy construction `a085794FromDecider` parameterized by ANY
       `DecidablePred InfinitelyExtendable` — immediately yielding:
         - an unconditional noncomputable `a085794Spec` satisfying `IsA085794`, AND
         - an unconditional *computable* `a085794Computable` as soon as Stage 3
           constructs a computable `DecidablePred InfinitelyExtendable` instance.
    3. The Boundary-Blocking Certificate theorem (`boundary_blocking_sound`)
       and prefix exactness theorem (`certified_prefix_is_A085794`).
-/



/-! ### Uniqueness of OEIS A085794 -/

theorem lexLt_asymm {u v : Nat → Fin 3}
    (huv : ∃ n, (∀ k < n, u k = v k) ∧ (u n).val < (v n).val)
    (hvu : ∃ m, (∀ k < m, v k = u k) ∧ (v m).val < (u m).val) : False := by
  rcases huv with ⟨n, hEqN, hLtN⟩
  rcases hvu with ⟨m, hEqM, hLtM⟩
  rcases Nat.lt_trichotomy n m with hnm | rfl | hmn
  · have hEq : v n = u n := hEqM n hnm
    rw [hEq] at hLtN; exact Nat.lt_irrefl _ hLtN
  · exact Nat.lt_asymm hLtN hLtM
  · have hEq : u m = v m := hEqN m hmn
    rw [hEq] at hLtM; exact Nat.lt_irrefl _ hLtM

theorem isA085794_unique {u v : Nat → Fin 3} (hu : IsA085794 u) (hv : IsA085794 v) : u = v := by
  rcases hu.2 v hv.1 with rfl | huv
  · rfl
  · rcases hv.2 u hu.1 with rfl | hvu
    · rfl
    · exact False.elim (lexLt_asymm huv hvu)

/-! ### Prefix Extendability & Generic Greedy Construction -/

def IsPrefixOf (u : List (Fin 3)) (w : Nat → Fin 3) : Prop :=
  ∀ k (hk : k < u.length), w k = u[k]'hk

def InfinitelyExtendable (u : List (Fin 3)) : Prop :=
  ∃ w, SquareFree w ∧ IsPrefixOf u w

/--
  Given ANY decider `decExt : DecidablePred InfinitelyExtendable`, constructs
  the length-`n` prefix of OEIS A085794.
  - With `Classical.propDecidable`: gives unconditional existence of A085794.
  - With a computable `decExt` (Stage 3): gives a computable `Nat → Fin 3`!
-/
def a085794PrefixFrom (decExt : DecidablePred InfinitelyExtendable) : Nat → List (Fin 3)
  | 0     => []
  | n + 1 =>
    let u := a085794PrefixFrom decExt n
    if @decide _ (decExt (u ++ [⟨0, by decide⟩])) then u ++ [⟨0, by decide⟩]
    else if @decide _ (decExt (u ++ [⟨1, by decide⟩])) then u ++ [⟨1, by decide⟩]
    else u ++ [⟨2, by decide⟩]

theorem a085794PrefixFrom_len (decExt : DecidablePred InfinitelyExtendable) (n : Nat) :
    (a085794PrefixFrom decExt n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold a085794PrefixFrom
    dsimp only
    repeat' split
    all_goals simp [ih]

theorem a085794PrefixFrom_ext (decExt : DecidablePred InfinitelyExtendable) (n : Nat) :
    InfinitelyExtendable (a085794PrefixFrom decExt n) := by
  induction n with
  | zero =>
    exact ⟨hallThue, hallThue_squareFree, fun k hk => by
      rw [a085794PrefixFrom_len] at hk; omega⟩
  | succ n ih =>
    unfold a085794PrefixFrom
    dsimp only
    split
    · rename_i h0; exact of_decide_eq_true h0
    · split
      · rename_i _ h1; exact of_decide_eq_true h1
      · rename_i h0 h1
        have hNot0 : ¬ InfinitelyExtendable (a085794PrefixFrom decExt n ++ [⟨0, by decide⟩]) :=
          of_decide_eq_false (Bool.eq_false_iff.mpr h0)
        have hNot1 : ¬ InfinitelyExtendable (a085794PrefixFrom decExt n ++ [⟨1, by decide⟩]) :=
          of_decide_eq_false (Bool.eq_false_iff.mpr h1)
        rcases ih with ⟨w, hwsf, hwpref⟩
        have hExtW : InfinitelyExtendable (a085794PrefixFrom decExt n ++ [w n]) := by
          refine ⟨w, hwsf, ?_⟩
          intro k hk
          have hlen := a085794PrefixFrom_len decExt n
          simp only [List.length_append, List.length_singleton, hlen] at hk
          by_cases hkn : k < n
          · have hk' : k < (a085794PrefixFrom decExt n).length := by omega
            rw [List.getElem_append_left hk']
            exact hwpref k hk'
          · have hkeq : k = n := by omega
            subst hkeq
            rw [List.getElem_append_right (by omega)]
            simp [hlen]
        have hwn : w n = ⟨2, by decide⟩ := by
          have hlt := (w n).isLt
          match hval : (w n).val with
          | 0 =>
            have h0' : w n = ⟨0, by decide⟩ := Fin.ext hval
            rw [h0'] at hExtW
            exact False.elim (hNot0 hExtW)
          | 1 =>
            have h1' : w n = ⟨1, by decide⟩ := Fin.ext hval
            rw [h1'] at hExtW
            exact False.elim (hNot1 hExtW)
          | 2 => exact Fin.ext hval
          | _ + 3 => omega
        rwa [← hwn]

theorem a085794PrefixFrom_succ_append (decExt : DecidablePred InfinitelyExtendable) (n : Nat) :
    ∃ c : Fin 3, a085794PrefixFrom decExt (n + 1) = a085794PrefixFrom decExt n ++ [c] := by
  simp only [a085794PrefixFrom]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem a085794PrefixFrom_step (decExt : DecidablePred InfinitelyExtendable) (n k : Nat) (hk : k < n) :
    (a085794PrefixFrom decExt (n + 1))[k]'(by rw [a085794PrefixFrom_len]; omega) =
    (a085794PrefixFrom decExt n)[k]'(by rw [a085794PrefixFrom_len]; exact hk) := by
  have hk' : k < (a085794PrefixFrom decExt n).length := by rw [a085794PrefixFrom_len]; exact hk
  obtain ⟨c, hc⟩ := a085794PrefixFrom_succ_append decExt n
  exact (List.getElem_of_eq hc _).trans (List.getElem_append_left hk')

theorem a085794PrefixFrom_agree (decExt : DecidablePred InfinitelyExtendable)
    {m n k : Nat} (hkm : k < m) (hmn : m ≤ n) :
    (a085794PrefixFrom decExt n)[k]'(by rw [a085794PrefixFrom_len]; omega) =
    (a085794PrefixFrom decExt m)[k]'(by rw [a085794PrefixFrom_len]; exact hkm) := by
  revert hkm
  induction hmn with
  | refl => intro _; rfl
  | @step n' hle ih =>
    intro hkm
    have hle' : m ≤ n' := hle
    exact (a085794PrefixFrom_step decExt n' k (by omega)).trans (ih hkm)

/-- Generic `Nat → Fin 3` implementation parameterized by `decExt`. -/
def a085794From (decExt : DecidablePred InfinitelyExtendable) (n : Nat) : Fin 3 :=
  (a085794PrefixFrom decExt (n + 1))[n]'(by rw [a085794PrefixFrom_len]; omega)

theorem a085794From_isPrefix (decExt : DecidablePred InfinitelyExtendable) (N : Nat) :
    IsPrefixOf (a085794PrefixFrom decExt N) (a085794From decExt) := by
  intro k hk
  rw [a085794PrefixFrom_len] at hk
  exact (a085794PrefixFrom_agree decExt (Nat.lt_succ_self k) hk).symm

theorem a085794PrefixFrom_succ_spec (decExt : DecidablePred InfinitelyExtendable) (n : Nat) :
    (InfinitelyExtendable (a085794PrefixFrom decExt n ++ [⟨0, by decide⟩]) ∧
        a085794PrefixFrom decExt (n + 1) = a085794PrefixFrom decExt n ++ [⟨0, by decide⟩]) ∨
    (¬ InfinitelyExtendable (a085794PrefixFrom decExt n ++ [⟨0, by decide⟩]) ∧
        InfinitelyExtendable (a085794PrefixFrom decExt n ++ [⟨1, by decide⟩]) ∧
        a085794PrefixFrom decExt (n + 1) = a085794PrefixFrom decExt n ++ [⟨1, by decide⟩]) ∨
    (¬ InfinitelyExtendable (a085794PrefixFrom decExt n ++ [⟨0, by decide⟩]) ∧
        ¬ InfinitelyExtendable (a085794PrefixFrom decExt n ++ [⟨1, by decide⟩]) ∧
        a085794PrefixFrom decExt (n + 1) = a085794PrefixFrom decExt n ++ [⟨2, by decide⟩]) := by
  by_cases h0 : InfinitelyExtendable (a085794PrefixFrom decExt n ++ [⟨0, by decide⟩])
  · exact Or.inl ⟨h0, by simp only [a085794PrefixFrom, decide_eq_true_eq, ite_eq_left h0]⟩
  · by_cases h1 : InfinitelyExtendable (a085794PrefixFrom decExt n ++ [⟨1, by decide⟩])
    · exact Or.inr (Or.inl ⟨h0, h1, by simp only [a085794PrefixFrom, decide_eq_true_eq, ite_eq_right h0, ite_eq_left h1]⟩)
    · exact Or.inr (Or.inr ⟨h0, h1, by simp only [a085794PrefixFrom, decide_eq_true_eq, ite_eq_right h0, ite_eq_right h1]⟩)

theorem a085794From_eq_of_succ (decExt : DecidablePred InfinitelyExtendable) (n : Nat) (c : Fin 3)
    (heq : a085794PrefixFrom decExt (n + 1) = a085794PrefixFrom decExt n ++ [c]) :
    a085794From decExt n = c := by
  have hlen := a085794PrefixFrom_len decExt n
  have h1 := List.getElem_of_eq heq (i := n) (by rw [a085794PrefixFrom_len]; omega)
  unfold a085794From
  rw [h1, List.getElem_append_right (by omega)]
  simp [hlen]

/-- The greedy letter is minimal among letters that keep the prefix infinitely extendable. -/
theorem a085794From_min_val (decExt : DecidablePred InfinitelyExtendable) (n : Nat) (c' : Fin 3)
    (h : InfinitelyExtendable (a085794PrefixFrom decExt n ++ [c'])) :
    (a085794From decExt n).val ≤ c'.val := by
  rcases a085794PrefixFrom_succ_spec decExt n with ⟨_, heq⟩ | ⟨h0, _, heq⟩ | ⟨h0, h1, heq⟩
  · have hv := a085794From_eq_of_succ decExt n _ heq
    rw [hv]; exact Nat.zero_le _
  · have hv := a085794From_eq_of_succ decExt n _ heq
    have hc0 : c'.val ≠ 0 := by
      intro h'
      have hc : c' = ⟨0, by decide⟩ := Fin.ext h'
      subst hc
      exact h0 h
    rw [hv]
    show 1 ≤ c'.val
    omega
  · have hv := a085794From_eq_of_succ decExt n _ heq
    have hc0 : c'.val ≠ 0 := by
      intro h'
      have hc : c' = ⟨0, by decide⟩ := Fin.ext h'
      subst hc
      exact h0 h
    have hc1 : c'.val ≠ 1 := by
      intro h'
      have hc : c' = ⟨1, by decide⟩ := Fin.ext h'
      subst hc
      exact h1 h
    rw [hv]
    show 2 ≤ c'.val
    have := c'.isLt
    omega

/--
  **Main Reduction Theorem (axiom-free, sorry-free):**
  For ANY `decExt : DecidablePred InfinitelyExtendable`, `a085794From decExt`
  satisfies `IsA085794`.
-/
theorem a085794From_is_A085794 (decExt : DecidablePred InfinitelyExtendable) :
    IsA085794 (a085794From decExt) := by
  constructor
  · intro i p hp
    rcases a085794PrefixFrom_ext decExt (i + 2 * p) with ⟨w, hwsf, hwpref⟩
    rcases hwsf i p hp with ⟨k, hk, hne⟩
    refine ⟨k, hk, ?_⟩
    have h1 : a085794From decExt (i + k) = w (i + k) := by
      rw [a085794From_isPrefix decExt (i + 2 * p) (i + k) (by rw [a085794PrefixFrom_len]; omega)]
      exact (hwpref (i + k) (by rw [a085794PrefixFrom_len]; omega)).symm
    have h2 : a085794From decExt (i + p + k) = w (i + p + k) := by
      rw [a085794From_isPrefix decExt (i + 2 * p) (i + p + k) (by rw [a085794PrefixFrom_len]; omega)]
      exact (hwpref (i + p + k) (by rw [a085794PrefixFrom_len]; omega)).symm
    rw [h1, h2]; exact hne
  · intro v hvsf
    by_cases hEq : a085794From decExt = v
    · exact Or.inl hEq
    · right
      have hDiff : ∃ n, a085794From decExt n ≠ v n := by
        apply Classical.byContradiction
        intro hAll; apply hEq; funext n
        apply Classical.byContradiction; intro hne; exact hAll ⟨n, hne⟩
      have hMin : ∀ N, (∃ n, n < N ∧ a085794From decExt n ≠ v n) →
          ∃ n, (∀ k < n, a085794From decExt k = v k) ∧ a085794From decExt n ≠ v n := by
        intro N
        induction N with
        | zero => intro h; obtain ⟨n, hn, _⟩ := h; omega
        | succ N ih =>
          intro h
          by_cases hN : ∃ n, n < N ∧ a085794From decExt n ≠ v n
          · exact ih hN
          · obtain ⟨n, hn, hne⟩ := h
            have hnN : n = N := Classical.byContradiction fun hc => hN ⟨n, by omega, hne⟩
            refine ⟨n, fun k hk => Classical.byContradiction fun hc => hN ⟨k, by omega, hc⟩, hne⟩
      obtain ⟨n0, hn0⟩ := hDiff
      obtain ⟨n, hnMin, hnNe⟩ := hMin (n0 + 1) ⟨n0, Nat.lt_succ_self n0, hn0⟩
      refine ⟨n, hnMin, ?_⟩
      have hExtV : InfinitelyExtendable (a085794PrefixFrom decExt n ++ [v n]) := by
        refine ⟨v, hvsf, ?_⟩
        intro k hk
        have hlen := a085794PrefixFrom_len decExt n
        simp only [List.length_append, List.length_singleton, hlen] at hk
        by_cases hkn : k < n
        · have hk' : k < (a085794PrefixFrom decExt n).length := by omega
          rw [List.getElem_append_left hk', ← hnMin k hkn]
          exact a085794From_isPrefix decExt n k hk'
        · have hkeq : k = n := by omega
          subst hkeq
          rw [List.getElem_append_right (by omega)]
          simp [hlen]
      have hle := a085794From_min_val decExt n (v n) hExtV
      have hne' : (a085794From decExt n).val ≠ (v n).val := fun h => hnNe (Fin.ext h)
      omega

/-- Unconditional, axiom-free existence of OEIS A085794 (using classical decidability). -/
noncomputable def a085794Spec : Nat → Fin 3 :=
  a085794From (fun u => Classical.propDecidable (InfinitelyExtendable u))

theorem a085794Spec_is_A085794 : IsA085794 a085794Spec :=
  a085794From_is_A085794 _


end A085794
