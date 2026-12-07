/-
  OEIS A085794: Kernel-Certified First 500 Values of `a085794Computable`

  OEIS A085794 (lexicographically least infinite square-free ternary word; OEIS uses
  alphabet `{1, 2, 3}`, corresponding to `0, 1, 2` here via `+ 1`) lists 104 verified
  terms on the OEIS website.

  This module states the exact first 500 concrete values (`a085794First500`) and proves,
  using ONLY the 3 standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound` —
  zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`), that:
    1. `isA085794_eq_first500`: ANY word satisfying `IsA085794` agrees with `a085794First500`
       on all indices `0 .. 499`.
    2. `a085794Computable_eq_first500`: our total computable function `a085794Computable`
       equals `a085794First500[k]` for every `k < 500`.

  Proof method (100% pure Lean 4 C++ kernel checked):
    - Infinite extendability of `a085794First500` via `boundary_blocking_sound` glued to
      the permuted shifted Hall–Thue word `Z500 i = 2 - hallThue (1 + i)` (which avoids `2 1 2`)
      and a compact `O(L log L)` breaker-position square-free certificate for the 1002-letter
      concatenated prefix.
    - Lexicographical minimality at every position `k < 500` via short finite dead-end trees
      (`DeadCert`, max depth 6) refuting every smaller choice `c < a085794First500[k]`.
-/

import Lean
import MathCS.OEIS.A085794.PaperIII
import MathCS.OEIS.A085794.CertGenerator

namespace A085794

/-! ### 1. Concrete First 500 Values of OEIS A085794 (over `Fin 3`, `{0, 1, 2}`) -/

/-- The exact first 500 values of OEIS A085794 over `Fin 3` (`0, 1, 2`; add `1` for `{1, 2, 3}`). -/
def a085794First500 : List (Fin 3) := [
  0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2,
  0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2,
  1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0,
  2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2,
  1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0,
  2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2,
  0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0,
  1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0,
  2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0,
  2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2,
  1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0,
  2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1,
  2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2,
  0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2,
  1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0,
  2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1,
  2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2,
  0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2,
  0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0,
  2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2
]

/-! ### 2. Hall–Thue Triple-Avoidance & Fast Kernel `tm` Evaluator -/

/-- The Hall–Thue word avoids the triple `0 1 0`. -/
theorem hallThue_avoids_010 : AvoidsTriple hallThue 0 1 0 := by
  intro i ⟨h0, h1, h2⟩
  have hv0 : zeroPos (i + 1) - zeroPos i - 1 = 0 := congrArg Fin.val h0
  have hv1 : zeroPos (i + 2) - zeroPos (i + 1) - 1 = 1 := congrArg Fin.val h1
  have hv2 : zeroPos (i + 3) - zeroPos (i + 2) - 1 = 0 := congrArg Fin.val h2
  have hb0 := (zeroPos_step_bounds i).1
  have hb1 := (zeroPos_step_bounds (i + 1)).1
  have hb2 := (zeroPos_step_bounds (i + 2)).1
  have e2 : i + 1 + 1 = i + 2 := by omega
  have e3 : i + 2 + 1 = i + 3 := by omega
  rw [e2] at hb1
  rw [e3] at hb2
  have hz1 : zeroPos (i + 1) = zeroPos i + 1 := by omega
  have hz2 : zeroPos (i + 2) = zeroPos i + 3 := by omega
  have hz3 : zeroPos (i + 3) = zeroPos i + 4 := by omega
  have hf0 : tm (zeroPos i) = false := zeroPos_is_false i
  have hf1 : tm (zeroPos i + 1) = false := by rw [← hz1]; exact zeroPos_is_false (i + 1)
  have hf2 : tm (zeroPos i + 3) = false := by rw [← hz2]; exact zeroPos_is_false (i + 2)
  have hf3 : tm (zeroPos i + 4) = false := by rw [← hz3]; exact zeroPos_is_false (i + 3)
  rcases nat_even_or_odd (zeroPos i) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have e0 : zeroPos i = 2 * m := by omega
    rw [e0] at hf0 hf1
    exact tm_block_ne m (hf0.trans hf1.symm)
  · have e2 : zeroPos i + 3 = 2 * (m + 2) := by omega
    have e3 : zeroPos i + 4 = 2 * (m + 2) + 1 := by omega
    rw [e2] at hf2
    rw [e3] at hf3
    exact tm_block_ne (m + 2) (hf2.trans hf3.symm)

/-- Involution `0 ↦ 2, 1 ↦ 1, 2 ↦ 0` on `Fin 3`. -/
def sigma500 (c : Fin 3) : Fin 3 := ⟨2 - c.val, by omega⟩

theorem sigma500_inj {a b : Fin 3} (h : sigma500 a = sigma500 b) : a = b := by
  have hv : 2 - a.val = 2 - b.val := congrArg Fin.val h
  have ha := a.isLt
  have hb := b.isLt
  exact Fin.ext (by omega)

/-- Permuted, shifted Hall–Thue tail used for boundary blocking: `Z500 i = sigma500 (hallThue (1 + i))`. -/
def Z500 (i : Nat) : Fin 3 := sigma500 (hallThue (1 + i))

theorem Z500_squareFree : SquareFree Z500 := by
  intro i p hp
  rcases hallThue_squareFree (1 + i) p hp with ⟨k, hk, hne⟩
  refine ⟨k, hk, fun heq => hne (sigma500_inj ?_)⟩
  have e1 : 1 + (i + k) = 1 + i + k := by omega
  have e2 : 1 + (i + p + k) = 1 + i + p + k := by omega
  simpa [Z500, e1, e2] using heq

theorem Z500_avoids_212 : AvoidsTriple Z500 2 1 2 := by
  intro i ⟨h0, h1, h2⟩
  apply hallThue_avoids_010 (1 + i)
  have e1 : 1 + (i + 1) = 1 + i + 1 := by omega
  have e2 : 1 + (i + 2) = 1 + i + 2 := by omega
  refine ⟨sigma500_inj h0, sigma500_inj (by rwa [← e1]), sigma500_inj (by rwa [← e2])⟩

/-- Structurally recursive binary-popcount parity (equals `tm n` for `n < 2^fuel`). -/
def tmBit : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, n =>
    cond (Nat.beq (Nat.mod n 2) 0)
      (tmBit fuel (Nat.div n 2))
      (Bool.not (tmBit fuel (Nat.div n 2)))

theorem tm_eq_tmBit : ∀ (fuel n : Nat), n < 2 ^ fuel → tm n = tmBit fuel n
  | 0, n, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [tm, tmBit]
  | fuel + 1, n, hn => by
    unfold tmBit
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hev : n % 2 = 0
    · have hbeq : Nat.beq (Nat.mod n 2) 0 = true := by
        change Nat.beq (n % 2) 0 = true; rw [hev]; rfl
      simp only [hbeq, Bool.cond_true]
      have hnEq : n = 2 * (n / 2) := by omega
      have hdivLt : n / 2 < 2 ^ fuel := by omega
      have htm : tm n = tm (2 * (n / 2)) := congrArg tm hnEq
      rw [htm, tm_two_mul]
      exact tm_eq_tmBit fuel (n / 2) hdivLt
    · have hbeq : Nat.beq (Nat.mod n 2) 0 = false := by
        change Nat.beq (n % 2) 0 = false
        cases h : Nat.beq (n % 2) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hev
      simp only [hbeq, Bool.cond_false]
      have hnEq : n = 2 * (n / 2) + 1 := by omega
      have hdivLt : n / 2 < 2 ^ fuel := by omega
      have htm : tm n = tm (2 * (n / 2) + 1) := congrArg tm hnEq
      rw [htm, tm_two_mul_add_one]
      rw [tm_eq_tmBit fuel (n / 2) hdivLt]
      rfl

private theorem nextZero_of_tmBit {m : Nat} (hm : m + 2 < 2048) :
    (tmBit 11 m = false → nextZero m = m) ∧
    (tmBit 11 m = true → tmBit 11 (m + 1) = false → nextZero m = m + 1) ∧
    (tmBit 11 m = true → tmBit 11 (m + 1) = true → tmBit 11 (m + 2) = false → nextZero m = m + 2) := by
  have ht0 : tm m = tmBit 11 m := tm_eq_tmBit 11 m (by omega)
  have ht1 : tm (m + 1) = tmBit 11 (m + 1) := tm_eq_tmBit 11 (m + 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro h0; unfold nextZero; rw [ht0, h0]; rfl
  · intro h0 h1; unfold nextZero; rw [ht0, h0, ht1, h1]; rfl
  · intro h0 h1 _; unfold nextZero; rw [ht0, h0, ht1, h1]; rfl

theorem zeroPos_one_eq : zeroPos 1 = 3 := by
  have h0 : zeroPos 0 = 0 := rfl
  change nextZero (zeroPos 0 + 1) = 3
  rw [h0]
  exact (nextZero_of_tmBit (m := 1) (by decide)).2.2 (by decide) (by decide) (by decide)

theorem Z500_zero : Z500 0 = 1 := by
  have hz1 : zeroPos 1 = 3 := zeroPos_one_eq
  have hz2 : zeroPos 2 = 5 := by
    change nextZero (zeroPos 1 + 1) = 5; rw [hz1]
    exact (nextZero_of_tmBit (m := 4) (by decide)).2.1 (by decide) (by decide)
  apply Fin.ext
  change 2 - (zeroPos 2 - zeroPos 1 - 1) = 1
  rw [hz1, hz2]

theorem Z500_one : Z500 1 = 2 := by
  have hz1 : zeroPos 1 = 3 := zeroPos_one_eq
  have hz2 : zeroPos 2 = 5 := by
    change nextZero (zeroPos 1 + 1) = 5; rw [hz1]
    exact (nextZero_of_tmBit (m := 4) (by decide)).2.1 (by decide) (by decide)
  have hz3 : zeroPos 3 = 6 := by
    change nextZero (zeroPos 2 + 1) = 6; rw [hz2]
    exact (nextZero_of_tmBit (m := 6) (by decide)).1 (by decide)
  apply Fin.ext
  change 2 - (zeroPos 3 - zeroPos 2 - 1) = 2
  rw [hz2, hz3]

/-! ### 3. Pure-Kernel Certificate Checkers (`WordTree`, Hall–Thue Tail, Breakers, Dead-End Trees) -/

/-- Balanced binary tree whose leaves pack 32 ternary letters each in base 4 (`4^32 < 2^64`). -/
inductive WordTree where
  | leaf (bits : Nat)
  | node (l r : WordTree)

def WordTree.getLeaf : Nat → WordTree → Nat
  | _, .leaf bits => bits
  | k, .node l r =>
    cond (Nat.beq (Nat.mod k 2) 0) (WordTree.getLeaf (Nat.div k 2) l) (WordTree.getLeaf (Nat.div k 2) r)

def WordTree.get (t : WordTree) (i : Nat) : Nat :=
  Nat.mod (Nat.div (t.getLeaf (Nat.div i 32)) (A085794Cert.pow4 (Nat.mod i 32))) 4

/-- Check that `t.get (idx + j) = (ws[j]).val` for all elements of `ws`. -/
def checkPrefixEq (t : WordTree) : Nat → List (Fin 3) → Bool
  | _, [] => true
  | idx, c :: rest =>
    cond (Nat.beq (t.get idx) c.val) (checkPrefixEq t (Nat.add idx 1) rest) false

/-- Check that `t.get (base + j) = (Z500 j).val` for `count` steps, tracking `zeroPos (1 + j)`. -/
def checkZ500Tail (t : WordTree) (base : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | count + 1, j, z =>
    cond (Nat.ble (Nat.add z 4) 2048)
      (cond (tmBit 11 (Nat.add z 1))
        (cond (tmBit 11 (Nat.add z 2))
          (cond (tmBit 11 (Nat.add z 3)) false
            (cond (Nat.beq (t.get (Nat.add base j)) 0)
              (checkZ500Tail t base count (Nat.add j 1) (Nat.add z 3)) false))
          (cond (Nat.beq (t.get (Nat.add base j)) 1)
            (checkZ500Tail t base count (Nat.add j 1) (Nat.add z 2)) false))
        (cond (Nat.beq (t.get (Nat.add base j)) 2)
          (checkZ500Tail t base count (Nat.add j 1) (Nat.add z 1)) false))
      false

/-- Breaker-position checker for period `p` on a word of length `L`. -/
def checkBreakers (t : WordTree) (L p cov : Nat) : List Nat → Bool
  | [] => Nat.ble (Nat.add (Nat.sub L (Nat.mul 2 p)) 1) cov
  | b :: rest =>
    cond (Nat.ble (Nat.add b 1) (Nat.add cov p))
      (cond (Nat.ble (Nat.add b p) (Nat.sub L 1))
        (cond (Nat.beq (t.get b) (t.get (Nat.add b p))) false
          (checkBreakers t L p (Nat.add b 1) rest))
        false)
      false

/-- Check consecutive periods `p, p+1, ...` from a list of breaker lists. -/
def checkPeriodRange (t : WordTree) (L : Nat) : Nat → List (List Nat) → Bool
  | _, [] => true
  | p, bs :: rest =>
    cond (checkBreakers t L p 0 bs) (checkPeriodRange t L (Nat.add p 1) rest) false

/-- Dead-end refutation tree for lexicographical minimality. -/
inductive DeadCert where
  | sq (p : Nat)
  | br (c0 c1 c2 : DeadCert)

/-- Read letter `idx` of `(W.take prefLen) ++ ext` (where `ext` is stored reversed of length `extLen`). -/
def getExtRev (t : WordTree) (prefLen : Nat) (extRev : List Nat) (extLen idx : Nat) : Nat :=
  cond (Nat.ble (Nat.add idx 1) prefLen)
    (t.get idx)
    (extRev.getD (Nat.sub (Nat.sub (Nat.add prefLen extLen) 1) idx) 9)

def checkEqRange (t : WordTree) (prefLen : Nat) (extRev : List Nat) (extLen a b : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    cond (Nat.beq (getExtRev t prefLen extRev extLen (Nat.add a k))
                  (getExtRev t prefLen extRev extLen (Nat.add b k)))
      (checkEqRange t prefLen extRev extLen a b k)
      false

def checkDead (t : WordTree) (prefLen : Nat) (extRev : List Nat) (extLen : Nat) : DeadCert → Bool
  | .sq p =>
    let total := Nat.add prefLen extLen
    cond (Nat.ble 1 p)
      (cond (Nat.ble (Nat.mul 2 p) total)
        (checkEqRange t prefLen extRev extLen (Nat.sub total (Nat.mul 2 p)) (Nat.sub total p) p)
        false)
      false
  | .br c0 c1 c2 =>
    let l1 := Nat.add extLen 1
    cond (checkDead t prefLen (0 :: extRev) l1 c0)
      (cond (checkDead t prefLen (1 :: extRev) l1 c1)
        (checkDead t prefLen (2 :: extRev) l1 c2) false)
      false

/-- For each position `k < 500`, check dead-end certificates for all `c < t.get k`. -/
def checkMinRange (t : WordTree) : Nat → List (Option DeadCert × Option DeadCert) → Bool
  | _, [] => true
  | k, (cert0, cert1) :: rest =>
    let chosen := t.get k
    let ok0 :=
      cond (Nat.ble 1 chosen)
        (match cert0 with | none => false | some c0 => checkDead t k [0] 1 c0)
        true
    let ok1 :=
      cond (Nat.ble 2 chosen)
        (match cert1 with | none => false | some c1 => checkDead t k [1] 1 c1)
        true
    cond ok0 (cond ok1 (checkMinRange t (Nat.add k 1) rest) false) false

/-! ### 4. Soundness Proofs for the Pure-Kernel Checkers -/

private theorem cond_tt {b1 b2 : Bool} (h : cond b1 b2 false = true) : b1 = true ∧ b2 = true := by
  cases b1 with
  | false => simp at h
  | true => exact ⟨rfl, h⟩

private theorem cond_ft {b1 b2 : Bool} (h : cond b1 false b2 = true) : b1 = false ∧ b2 = true := by
  cases b1 with
  | true => simp at h
  | false => exact ⟨rfl, h⟩

private theorem checkPrefixEq_sound (t : WordTree) :
    ∀ (idx : Nat) (ws : List (Fin 3)),
      checkPrefixEq t idx ws = true →
      ∀ k (hk : k < ws.length), t.get (idx + k) = (ws[k]'hk).val
  | _, [], _, _, hk => by simp at hk
  | idx, c :: rest, h, k, hk => by
    unfold checkPrefixEq at h
    rcases cond_tt h with ⟨hc, hrest⟩
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      exact Nat.eq_of_beq_eq_true hc
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      have ih := checkPrefixEq_sound t (idx + 1) rest hrest k' hk'
      have e : idx + (k' + 1) = idx + 1 + k' := by omega
      rw [e]; exact ih

private theorem checkZ500Tail_sound (t : WordTree) (base : Nat) :
    ∀ (count j z : Nat),
      z = zeroPos (1 + j) →
      checkZ500Tail t base count j z = true →
      ∀ m, m < count → t.get (base + j + m) = (Z500 (j + m)).val
  | 0, _, _, _, _, _, hm => by omega
  | count + 1, j, z, hz, h, m, hm => by
    unfold checkZ500Tail at h
    rcases cond_tt h with ⟨hzLt, h⟩
    have hzBound : z + 4 ≤ 2048 := Nat.le_of_ble_eq_true hzLt
    have hnz := nextZero_of_tmBit (m := z + 1) (by omega)
    have hstepEq : zeroPos (1 + j + 1) = nextZero (z + 1) := by rw [hz]; rfl
    cases hb1 : tmBit 11 (Nat.add z 1) with
    | false =>
      simp only [hb1, Bool.cond_false] at h
      rcases cond_tt h with ⟨hget, hnext⟩
      have hnz1 : zeroPos (1 + j + 1) = z + 1 := by rw [hstepEq]; exact hnz.1 hb1
      cases m with
      | zero =>
        simp only [Nat.add_zero]
        have heq := Nat.eq_of_beq_eq_true hget
        have hht : (hallThue (1 + j)).val = 0 := by
          change zeroPos (1 + j + 1) - zeroPos (1 + j) - 1 = 0
          rw [hnz1, ← hz]; omega
        change t.get (base + j) = 2 - (hallThue (1 + j)).val
        rw [hht]; exact heq
      | succ m' =>
        have hnextZ : z + 1 = zeroPos (1 + (j + 1)) := by
          have e : 1 + (j + 1) = 1 + j + 1 := by omega
          rw [e]; exact hnz1.symm
        have ih := checkZ500Tail_sound t base count (j + 1) (z + 1) hnextZ hnext m' (by omega)
        have e1 : base + j + (m' + 1) = base + (j + 1) + m' := by omega
        have e2 : j + (m' + 1) = j + 1 + m' := by omega
        rw [e1, e2]; exact ih
    | true =>
      simp only [hb1, Bool.cond_true] at h
      cases hb2 : tmBit 11 (Nat.add z 2) with
      | false =>
        simp only [hb2, Bool.cond_false] at h
        rcases cond_tt h with ⟨hget, hnext⟩
        have hnz2 : zeroPos (1 + j + 1) = z + 2 := by rw [hstepEq]; exact hnz.2.1 hb1 hb2
        cases m with
        | zero =>
          simp only [Nat.add_zero]
          have heq := Nat.eq_of_beq_eq_true hget
          have hht : (hallThue (1 + j)).val = 1 := by
            change zeroPos (1 + j + 1) - zeroPos (1 + j) - 1 = 1
            rw [hnz2, ← hz]; omega
          change t.get (base + j) = 2 - (hallThue (1 + j)).val
          rw [hht]; exact heq
        | succ m' =>
          have hnextZ : z + 2 = zeroPos (1 + (j + 1)) := by
            have e : 1 + (j + 1) = 1 + j + 1 := by omega
            rw [e]; exact hnz2.symm
          have ih := checkZ500Tail_sound t base count (j + 1) (z + 2) hnextZ hnext m' (by omega)
          have e1 : base + j + (m' + 1) = base + (j + 1) + m' := by omega
          have e2 : j + (m' + 1) = j + 1 + m' := by omega
          rw [e1, e2]; exact ih
      | true =>
        simp only [hb2, Bool.cond_true] at h
        cases hb3 : tmBit 11 (Nat.add z 3) with
        | true => simp [hb3] at h
        | false =>
          simp only [hb3, Bool.cond_false] at h
          rcases cond_tt h with ⟨hget, hnext⟩
          have hnz3 : zeroPos (1 + j + 1) = z + 3 := by rw [hstepEq]; exact hnz.2.2 hb1 hb2 hb3
          cases m with
          | zero =>
            simp only [Nat.add_zero]
            have heq := Nat.eq_of_beq_eq_true hget
            have hht : (hallThue (1 + j)).val = 2 := by
              change zeroPos (1 + j + 1) - zeroPos (1 + j) - 1 = 2
              rw [hnz3, ← hz]; omega
            change t.get (base + j) = 2 - (hallThue (1 + j)).val
            rw [hht]; exact heq
          | succ m' =>
            have hnextZ : z + 3 = zeroPos (1 + (j + 1)) := by
              have e : 1 + (j + 1) = 1 + j + 1 := by omega
              rw [e]; exact hnz3.symm
            have ih := checkZ500Tail_sound t base count (j + 1) (z + 3) hnextZ hnext m' (by omega)
            have e1 : base + j + (m' + 1) = base + (j + 1) + m' := by omega
            have e2 : j + (m' + 1) = j + 1 + m' := by omega
            rw [e1, e2]; exact ih

private theorem checkBreakers_sound (t : WordTree) (L p : Nat) :
    ∀ (bs : List Nat) (cov : Nat),
      checkBreakers t L p cov bs = true →
      ∀ i, cov ≤ i → i + 2 * p ≤ L →
        ∃ k < p, t.get (i + k) ≠ t.get (i + p + k)
  | [], cov, h, i, hcov, hle => by
    unfold checkBreakers at h
    have hgt : L - 2 * p + 1 ≤ cov := Nat.le_of_ble_eq_true h
    omega
  | b :: rest, cov, h, i, hcov, hle => by
    unfold checkBreakers at h
    rcases cond_tt h with ⟨hbCov, h⟩
    rcases cond_tt h with ⟨hbLen, h⟩
    rcases cond_ft h with ⟨hne, hrest⟩
    have hbCov' : b + 1 ≤ cov + p := Nat.le_of_ble_eq_true hbCov
    by_cases hib : i ≤ b
    · refine ⟨b - i, by omega, ?_⟩
      have e1 : i + (b - i) = b := by omega
      have e2 : i + p + (b - i) = b + p := by omega
      rw [e1, e2]
      intro heq
      have hbeq : Nat.beq (t.get b) (t.get (Nat.add b p)) = true := by
        change Nat.beq (t.get b) (t.get (b + p)) = true
        rw [heq]; exact Nat.beq_refl _
      rw [hbeq] at hne; cases hne
    · exact checkBreakers_sound t L p rest (b + 1) hrest i (by omega) hle

private theorem checkPeriodRange_sound (t : WordTree) (L : Nat) :
    ∀ (bss : List (List Nat)) (p0 : Nat),
      checkPeriodRange t L p0 bss = true →
      ∀ p, p0 ≤ p → p < p0 + bss.length →
        ∀ i, i + 2 * p ≤ L → ∃ k < p, t.get (i + k) ≠ t.get (i + p + k)
  | [], _, _, _, hp1, hp2 => by simp at hp2; omega
  | bs :: rest, p0, h, p, hp1, hp2 => by
    unfold checkPeriodRange at h
    rcases cond_tt h with ⟨hbs, hrest⟩
    by_cases hpeq : p = p0
    · subst hpeq
      intro i hle
      exact checkBreakers_sound t L p bs 0 hbs i (Nat.zero_le _) hle
    · have hpLt : p < (p0 + 1) + rest.length := by simp at hp2; omega
      exact checkPeriodRange_sound t L rest (p0 + 1) hrest p (by omega) hpLt

private theorem list_getD_eq_getElem {α : Type} :
    ∀ (l : List α) (i : Nat) (d : α) (hi : i < l.length), l.getD i d = l[i]'hi
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, i + 1, d, hi => by
    simp only [List.getD, List.getElem?_cons_succ, List.getElem_cons_succ]
    exact list_getD_eq_getElem rest i d (by simp at hi; omega)

private theorem getExtRev_eq (t : WordTree) (pref : List (Fin 3)) (ext : List (Fin 3))
    (hpref : ∀ i (hi : i < pref.length), t.get i = (pref[i]'hi).val) :
    ∀ idx (hidx : idx < (pref ++ ext).length),
      getExtRev t pref.length (ext.map Fin.val).reverse ext.length idx = ((pref ++ ext)[idx]'hidx).val := by
  intro idx hidx
  unfold getExtRev
  by_cases hlt : idx < pref.length
  · have hb : Nat.ble (Nat.add idx 1) pref.length = true :=
      Nat.ble_eq_true_of_le (show Nat.add idx 1 ≤ pref.length by change idx + 1 ≤ pref.length; omega)
    simp only [hb, Bool.cond_true]
    rw [List.getElem_append_left hlt]
    exact hpref idx hlt
  · have hb : Nat.ble (Nat.add idx 1) pref.length = false := by
      cases hc : Nat.ble (Nat.add idx 1) pref.length
      · rfl
      · have hle := Nat.le_of_ble_eq_true hc
        change idx + 1 ≤ pref.length at hle
        omega
    simp only [hb, Bool.cond_false]
    rw [List.getElem_append_right (by omega)]
    have hidxE : idx - pref.length < ext.length := by simp at hidx; omega
    have hrevPos : pref.length + ext.length - 1 - idx < (ext.map Fin.val).reverse.length := by
      simp; omega
    have hgetD : (ext.map Fin.val).reverse.getD (Nat.sub (Nat.sub (Nat.add pref.length ext.length) 1) idx) 9 =
        (ext.map Fin.val).reverse[pref.length + ext.length - 1 - idx]'hrevPos := by
      exact list_getD_eq_getElem _ _ _ hrevPos
    rw [hgetD, List.getElem_reverse, List.getElem_map]
    congr 2
    simp only [List.length_map]; omega

private theorem checkEqRange_sound (t : WordTree) (pref : List (Fin 3)) (ext : List (Fin 3))
    (hpref : ∀ i (hi : i < pref.length), t.get i = (pref[i]'hi).val)
    (a b : Nat) :
    ∀ k (ha : a + k ≤ (pref ++ ext).length) (hb : b + k ≤ (pref ++ ext).length),
      checkEqRange t pref.length (ext.map Fin.val).reverse ext.length a b k = true →
      ∀ j (hj : j < k), (pref ++ ext)[a + j]'(by omega) = (pref ++ ext)[b + j]'(by omega)
  | 0, _, _, _, _, hj => by omega
  | k + 1, ha, hb, h, j, hj => by
    unfold checkEqRange at h
    rcases cond_tt h with ⟨heqK, hrest⟩
    by_cases hjk : j = k
    · subst hjk
      have hv := Nat.eq_of_beq_eq_true heqK
      change getExtRev t pref.length (ext.map Fin.val).reverse ext.length (a + j) =
        getExtRev t pref.length (ext.map Fin.val).reverse ext.length (b + j) at hv
      rw [getExtRev_eq t pref ext hpref (a + j) (by omega),
          getExtRev_eq t pref ext hpref (b + j) (by omega)] at hv
      exact Fin.ext hv
    · exact checkEqRange_sound t pref ext hpref a b k (by omega) (by omega) hrest j (by omega)

private theorem checkDead_sound (t : WordTree) (pref : List (Fin 3))
    (hpref : ∀ i (hi : i < pref.length), t.get i = (pref[i]'hi).val) :
    ∀ (cert : DeadCert) (ext : List (Fin 3)),
      checkDead t pref.length (ext.map Fin.val).reverse ext.length cert = true →
      ¬ InfinitelyExtendable (pref ++ ext)
  | .sq p, ext, h, hInf => by
    unfold checkDead at h
    dsimp only at h
    rcases cond_tt h with ⟨hp1, h⟩
    rcases cond_tt h with ⟨h2p, heq⟩
    have hp1' : 1 ≤ p := Nat.le_of_ble_eq_true hp1
    have h2p' : 2 * p ≤ pref.length + ext.length := Nat.le_of_ble_eq_true h2p
    have hsf : FinSquareFree (pref ++ ext) := infinitelyExtendable_imp_extendableBy _ 0 hInf
    have hlen : (pref ++ ext).length = pref.length + ext.length := List.length_append
    have hall := checkEqRange_sound t pref ext hpref
      (pref.length + ext.length - 2 * p) (pref.length + ext.length - p) p
      (by omega) (by omega) heq
    rcases hsf (pref.length + ext.length - 2 * p) p (by omega) (by omega) with ⟨k, hk, hne⟩
    apply hne
    have h1 := hall k hk
    have h2 : (pref ++ ext)[pref.length + ext.length - 2 * p + p + k]'(by omega) =
        (pref ++ ext)[pref.length + ext.length - p + k]'(by omega) := by congr 1; omega
    rw [h2]; exact h1
  | .br c0 c1 c2, ext, h, hInf => by
    unfold checkDead at h
    dsimp only at h
    rcases cond_tt h with ⟨h0, h⟩
    rcases cond_tt h with ⟨h1, h2⟩
    rcases hInf with ⟨w, hwsf, hwpref⟩
    have hstep : ∀ c : Fin 3, InfinitelyExtendable (pref ++ (ext ++ [c])) → False := by
      intro c hc
      have hrev : ((ext ++ [c]).map Fin.val).reverse = c.val :: (ext.map Fin.val).reverse := by
        simp [List.map_append]
      have hlen1 : (ext ++ [c]).length = Nat.add ext.length 1 := by simp [List.length_append]
      match c, hc with
      | ⟨0, _⟩, hc =>
        have h0' : checkDead t pref.length (((ext ++ ([⟨0, by decide⟩] : List (Fin 3))).map Fin.val).reverse)
            (ext ++ ([⟨0, by decide⟩] : List (Fin 3))).length c0 = true := by rw [hrev, hlen1]; exact h0
        exact checkDead_sound t pref hpref c0 (ext ++ [⟨0, by decide⟩]) h0' hc
      | ⟨1, _⟩, hc =>
        have h1' : checkDead t pref.length (((ext ++ ([⟨1, by decide⟩] : List (Fin 3))).map Fin.val).reverse)
            (ext ++ ([⟨1, by decide⟩] : List (Fin 3))).length c1 = true := by rw [hrev, hlen1]; exact h1
        exact checkDead_sound t pref hpref c1 (ext ++ [⟨1, by decide⟩]) h1' hc
      | ⟨2, _⟩, hc =>
        have h2' : checkDead t pref.length (((ext ++ ([⟨2, by decide⟩] : List (Fin 3))).map Fin.val).reverse)
            (ext ++ ([⟨2, by decide⟩] : List (Fin 3))).length c2 = true := by rw [hrev, hlen1]; exact h2
        exact checkDead_sound t pref hpref c2 (ext ++ [⟨2, by decide⟩]) h2' hc
    have hExtNext : InfinitelyExtendable (pref ++ (ext ++ [w (pref ++ ext).length])) := by
      rw [← List.append_assoc]
      refine ⟨w, hwsf, ?_⟩
      intro k hk
      have hpe : (pref ++ ext).length = pref.length + ext.length := List.length_append
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < (pref ++ ext).length
      · rw [List.getElem_append_left hlt]; exact hwpref k hlt
      · have hkeq : k = (pref ++ ext).length := by omega
        subst hkeq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
    exact hstep (w (pref ++ ext).length) hExtNext

private theorem checkMinRange_sound (t : WordTree) (W : List (Fin 3))
    (hW : ∀ i (hi : i < W.length), t.get i = (W[i]'hi).val) :
    ∀ (certs : List (Option DeadCert × Option DeadCert)) (k0 : Nat)
      (hlen : k0 + certs.length ≤ W.length),
      checkMinRange t k0 certs = true →
      ∀ k (_hk1 : k0 ≤ k) (hk2 : k < k0 + certs.length),
        ∀ c : Fin 3, c.val < (W[k]'(by omega)).val →
          ¬ InfinitelyExtendable (W.take k ++ [c])
  | [], _, _, _, _, hk1, hk2 => by simp at hk2; omega
  | (cert0, cert1) :: rest, k0, hlen, h, k, hk1, hk2 => by
    unfold checkMinRange at h
    dsimp only at h
    rcases cond_tt h with ⟨hok0, h⟩
    rcases cond_tt h with ⟨hok1, hrest⟩
    by_cases hkeq : k = k0
    · subst hkeq
      intro c hcLt
      have htake : ∀ i (hi : i < (W.take k).length), t.get i = ((W.take k)[i]'hi).val := by
        intro i hi
        rw [List.getElem_take]
        exact hW i (by simp at hi; omega)
      have htkLen : (W.take k).length = k := by simp; omega
      have htkGet : t.get k = (W[k]'(by omega)).val := hW k (by omega)
      match c, hcLt with
      | ⟨0, _⟩, hc0 =>
        have hb1 : Nat.ble 1 (t.get k) = true := Nat.ble_eq_true_of_le (by rw [htkGet]; omega)
        simp only [hb1, Bool.cond_true] at hok0
        cases cert0 with
        | none => cases hok0
        | some d0 =>
          have hok0' : checkDead t (W.take k).length (([⟨0, by decide⟩] : List (Fin 3)).map Fin.val).reverse
              ([⟨0, by decide⟩] : List (Fin 3)).length d0 = true := by
            rw [htkLen]; exact hok0
          exact checkDead_sound t (W.take k) htake d0 [⟨0, by decide⟩] hok0'
      | ⟨1, _⟩, hc1 =>
        change 1 < (W[k]'(by omega)).val at hc1
        have hb2 : Nat.ble 2 (t.get k) = true := Nat.ble_eq_true_of_le (by rw [htkGet]; omega)
        simp only [hb2, Bool.cond_true] at hok1
        cases cert1 with
        | none => cases hok1
        | some d1 =>
          have hok1' : checkDead t (W.take k).length (([⟨1, by decide⟩] : List (Fin 3)).map Fin.val).reverse
              ([⟨1, by decide⟩] : List (Fin 3)).length d1 = true := by
            rw [htkLen]; exact hok1
          exact checkDead_sound t (W.take k) htake d1 [⟨1, by decide⟩] hok1'
      | ⟨2, _⟩, hc2 =>
        change 2 < (W[k]'(by omega)).val at hc2
        have := (W[k]'(by omega)).isLt; omega
    · have hk2' : k < (k0 + 1) + rest.length := by simp at hk2; omega
      exact checkMinRange_sound t W hW rest (k0 + 1) (by simp at hlen; omega) hrest k (by omega) hk2'

/-! ### 5. Untrusted Certificate Generation + Pure C++ Kernel Verification (Zero Axioms) -/

section Cert500Gen
open Lean Elab Command Meta

private def hasSuffixSqArr (w : Array Nat) : Nat := Id.run do
  let n := w.size
  let maxP := n / 2
  let last := w[n - 1]!
  for p in [1:maxP + 1] do
    if w[n - 1 - p]! == last then
      let mut eq := true
      let base1 := n - 2 * p
      let base2 := n - p
      for k in [:p - 1] do
        if w[base1 + k]! != w[base2 + k]! then
          eq := false
          break
      if eq then return p
  return 0

private def buildDeadCert (w : Array Nat) : Nat → Option DeadCert
  | 0 =>
    let p := hasSuffixSqArr w
    if p > 0 then some (.sq p) else none
  | d' + 1 =>
    let p := hasSuffixSqArr w
    if p > 0 then some (.sq p)
    else
      match buildDeadCert (w.push 0) d', buildDeadCert (w.push 1) d', buildDeadCert (w.push 2) d' with
      | some c0, some c1, some c2 => some (.br c0 c1 c2)
      | _, _, _ => none

private def buildWordTree (w : Array Nat) : WordTree :=
  let rec go (d bitPos baseIdx : Nat) : WordTree :=
    match d with
    | 0 => Id.run do
      let base := baseIdx * 32
      let mut bits : Nat := 0
      for off in [:32] do
        let pos := base + (31 - off)
        let v := if pos < w.size then w[pos]! else 0
        bits := bits * 4 + v
      return .leaf bits
    | d' + 1 =>
      let l := go d' (bitPos + 1) baseIdx
      let r := go d' (bitPos + 1) (baseIdx + (1 <<< bitPos))
      .node l r
  go 5 0 0

private def buildBreakersArr (w : Array Nat) (pLo pHi : Nat) : List (List Nat) := Id.run do
  let L := w.size
  let mut out : Array (List Nat) := #[]
  for p in [pLo:pHi] do
    let mut bs : Array Nat := #[]
    let mut cov := 0
    while cov + 2 * p <= L do
      let mut b := cov + p - 1
      let mut found := false
      while !found do
        if w[b]! != w[b + p]! then
          found := true
        else
          b := b - 1
      bs := bs.push b
      cov := b + 1
    out := out.push bs.toList
  return out.toList

private def wordTreeToExpr : WordTree → Expr
  | .leaf b => mkApp (mkConst ``WordTree.leaf) (mkNatLit b)
  | .node l r => mkApp2 (mkConst ``WordTree.node) (wordTreeToExpr l) (wordTreeToExpr r)

private def deadCertToExpr : DeadCert → Expr
  | .sq p => mkApp (mkConst ``DeadCert.sq) (mkNatLit p)
  | .br c0 c1 c2 => mkApp3 (mkConst ``DeadCert.br) (deadCertToExpr c0) (deadCertToExpr c1) (deadCertToExpr c2)

private def natListToExpr (xs : List Nat) : Expr :=
  let ty := mkConst ``Nat
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) ty
  let consC := mkApp (mkConst ``List.cons [Level.zero]) ty
  xs.foldr (fun v acc => mkApp2 consC (mkNatLit v) acc) nilE

private def natListListToExpr (xss : List (List Nat)) : Expr :=
  let ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) ty
  let consC := mkApp (mkConst ``List.cons [Level.zero]) ty
  xss.foldr (fun xs acc => mkApp2 consC (natListToExpr xs) acc) nilE

private def optDeadToExpr : Option DeadCert → Expr
  | none => mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``DeadCert)
  | some c => mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``DeadCert) (deadCertToExpr c)

private def minListToExpr (xs : List (Option DeadCert × Option DeadCert)) : Expr :=
  let optTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``DeadCert)
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) optTy optTy
  let mkP := mkApp2 (mkConst ``Prod.mk [Level.zero, Level.zero]) optTy optTy
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) pairTy
  let consC := mkApp (mkConst ``List.cons [Level.zero]) pairTy
  xs.foldr (fun (a, b) acc => mkApp2 consC (mkApp2 mkP (optDeadToExpr a) (optDeadToExpr b)) acc) nilE

elab "generate_a085794_500_cert" : command => do
  let w500Arr : Array Nat := a085794First500.toArray.map (·.val)
  let mut full := w500Arr
  let mut zPos : Nat := 3
  for _ in [:502] do
    let v :=
      if !tmBit 11 (zPos + 1) then (2, zPos + 1)
      else if !tmBit 11 (zPos + 2) then (1, zPos + 2)
      else (0, zPos + 3)
    full := full.push v.1
    zPos := v.2
  let tree := buildWordTree full
  let b0 := buildBreakersArr full 1 101
  let b1 := buildBreakersArr full 101 201
  let b2 := buildBreakersArr full 201 301
  let b3 := buildBreakersArr full 301 401
  let b4 := buildBreakersArr full 401 502
  let mut minCerts : Array (Option DeadCert × Option DeadCert) := #[]
  let mut pref : Array Nat := #[]
  for k in [:500] do
    let ch := w500Arr[k]!
    let c0 := if ch >= 1 then buildDeadCert (pref.push 0) 8 else none
    let c1 := if ch >= 2 then buildDeadCert (pref.push 1) 8 else none
    minCerts := minCerts.push (c0, c1)
    pref := pref.push ch

  liftTermElabM do
    A085794Cert.addDefOnly `A085794.cert500Tree (mkConst ``WordTree) (wordTreeToExpr tree)
    A085794Cert.addKernelBoolEqTrue `A085794.cert500_prefix_ok <|
      mkApp3 (mkConst ``checkPrefixEq) (mkConst `A085794.cert500Tree) (mkNatLit 0) (mkConst ``a085794First500)
    A085794Cert.addKernelBoolEqTrue `A085794.cert500_tail_ok <|
      mkAppN (mkConst ``checkZ500Tail) #[mkConst `A085794.cert500Tree, mkNatLit 500, mkNatLit 502, mkNatLit 0, mkNatLit 3]
    let bSpecs := #[(0, 1, b0), (1, 101, b1), (2, 201, b2), (3, 301, b3), (4, 401, b4)]
    for (idx, pLo, bs) in bSpecs do
      let bName := Name.mkStr2 "A085794" s!"cert500Breakers_{idx}"
      let okName := Name.mkStr2 "A085794" s!"cert500_breakers_{idx}_ok"
      let ty := mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat))
      A085794Cert.addDefOnly bName ty (natListListToExpr bs)
      A085794Cert.addKernelBoolEqTrue okName <|
        mkApp4 (mkConst ``checkPeriodRange) (mkConst `A085794.cert500Tree) (mkNatLit 1002) (mkNatLit pLo) (mkConst bName)
    let optTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``DeadCert)
    let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) optTy optTy
    let minTy := mkApp (mkConst ``List [Level.zero]) pairTy
    let fin3Ty := mkApp (mkConst ``Fin) (mkNatLit 3)
    A085794Cert.addKernelBoolEqTrue `A085794.cert500_len_ok <|
      mkApp2 (mkConst ``Nat.beq)
        (mkApp2 (mkConst ``List.length [Level.zero]) fin3Ty (mkConst ``a085794First500))
        (mkNatLit 500)
    A085794Cert.addDefOnly `A085794.cert500Min minTy (minListToExpr minCerts.toList)
    A085794Cert.addKernelBoolEqTrue `A085794.cert500_min_len_ok <|
      mkApp2 (mkConst ``Nat.beq)
        (mkApp2 (mkConst ``List.length [Level.zero]) pairTy (mkConst `A085794.cert500Min))
        (mkNatLit 500)
    A085794Cert.addKernelBoolEqTrue `A085794.cert500_min_ok <|
      mkApp3 (mkConst ``checkMinRange) (mkConst `A085794.cert500Tree) (mkNatLit 0) (mkConst `A085794.cert500Min)

generate_a085794_500_cert

end Cert500Gen

/-! ### 6. Main Certification Theorems (3 Standard Axioms Only) -/

theorem a085794First500_length : a085794First500.length = 500 :=
  Nat.eq_of_beq_eq_true cert500_len_ok

private theorem cert500Min_length : cert500Min.length = 500 :=
  Nat.eq_of_beq_eq_true cert500_min_len_ok

private theorem cert500_concat_match :
    ∀ idx, idx < 1002 → cert500Tree.get idx = (Concat a085794First500 Z500 idx).val := by
  intro idx hidx
  have hpref := checkPrefixEq_sound cert500Tree 0 a085794First500 cert500_prefix_ok
  have htail := checkZ500Tail_sound cert500Tree 500 502 0 3 zeroPos_one_eq.symm cert500_tail_ok
  unfold Concat
  by_cases hlt : idx < a085794First500.length
  · simp only [dite_eq_left hlt]
    simpa using hpref idx hlt
  · simp only [dite_eq_right hlt]
    have hlen : a085794First500.length = 500 := a085794First500_length
    have hm : idx - 500 < 502 := by omega
    have h := htail (idx - 500) hm
    have e1 : 500 + 0 + (idx - 500) = idx := by omega
    have e2 : 0 + (idx - 500) = idx - a085794First500.length := by omega
    rw [e1, e2] at h
    exact h

theorem a085794First500_infinitelyExtendable : InfinitelyExtendable a085794First500 := by
  have hpos : 0 < a085794First500.length := by rw [a085794First500_length]; omega
  have hlast : a085794First500[a085794First500.length - 1]'(by omega) = 2 := by
    have hpref := checkPrefixEq_sound cert500Tree 0 a085794First500 cert500_prefix_ok
    have h499 := hpref (a085794First500.length - 1) (by omega)
    have hidx : 0 + (a085794First500.length - 1) = 499 := by rw [a085794First500_length]
    rw [hidx] at h499
    have ht499 : cert500Tree.get 499 = 2 := by decide
    exact Fin.ext (h499.symm.trans ht499)
  refine ⟨Concat a085794First500 Z500, ?_, ?_⟩
  · apply boundary_blocking_sound a085794First500 Z500 2 1
      hpos hlast Z500_squareFree Z500_avoids_212 Z500_zero Z500_one
    intro i p hle hp
    have hlen : 2 * a085794First500.length + 2 = 1002 := by rw [a085794First500_length]
    rw [hlen] at hle
    have hpLe : p ≤ 501 := by omega
    have hdiff : ∃ k < p, cert500Tree.get (i + k) ≠ cert500Tree.get (i + p + k) := by
      by_cases h1 : p < 101
      · exact checkPeriodRange_sound cert500Tree 1002 cert500Breakers_0 1 cert500_breakers_0_ok p (by omega) h1 i hle
      · by_cases h2 : p < 201
        · exact checkPeriodRange_sound cert500Tree 1002 cert500Breakers_1 101 cert500_breakers_1_ok p (by omega) h2 i hle
        · by_cases h3 : p < 301
          · exact checkPeriodRange_sound cert500Tree 1002 cert500Breakers_2 201 cert500_breakers_2_ok p (by omega) h3 i hle
          · by_cases h4 : p < 401
            · exact checkPeriodRange_sound cert500Tree 1002 cert500Breakers_3 301 cert500_breakers_3_ok p (by omega) h4 i hle
            · have hb4 : cert500Breakers_4.length = 101 := rfl
              exact checkPeriodRange_sound cert500Tree 1002 cert500Breakers_4 401 cert500_breakers_4_ok p (by omega) (by rw [hb4]; omega) i hle
    rcases hdiff with ⟨k, hk, hne⟩
    refine ⟨k, hk, fun heq => hne ?_⟩
    rw [cert500_concat_match (i + k) (by omega), cert500_concat_match (i + p + k) (by omega)]
    exact congrArg Fin.val heq
  · intro k hk
    unfold Concat
    simp only [dite_eq_left hk]

theorem a085794First500_minimal :
    ∀ k (hk : k < a085794First500.length), ∀ c : Fin 3, c.val < (a085794First500[k]'hk).val →
      ¬ InfinitelyExtendable (a085794First500.take k ++ [c]) := by
  have hpref := checkPrefixEq_sound cert500Tree 0 a085794First500 cert500_prefix_ok
  have hW : ∀ i (hi : i < a085794First500.length), cert500Tree.get i = (a085794First500[i]'hi).val := by
    intro i hi; simpa using hpref i hi
  have hlenLe : 0 + cert500Min.length ≤ a085794First500.length := by
    rw [cert500Min_length, a085794First500_length]; omega
  have hmin := checkMinRange_sound cert500Tree a085794First500 hW cert500Min 0 hlenLe cert500_min_ok
  intro k hk c hc
  have hk' : k < 0 + cert500Min.length := by
    rw [cert500Min_length]; rw [a085794First500_length] at hk; omega
  exact hmin k (Nat.zero_le _) hk' c hc

/-- Any infinite word satisfying `IsA085794` agrees with `a085794First500` on all 500 positions. -/
theorem isA085794_eq_first500 {v : Nat → Fin 3} (hv : IsA085794 v) :
    ∀ k (hk : k < a085794First500.length), v k = a085794First500[k]'hk := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    rcases a085794First500_infinitelyExtendable with ⟨u, husf, hupref⟩
    by_cases hlt : (v k).val < (a085794First500[k]'hk).val
    · exfalso
      apply a085794First500_minimal k hk (v k) hlt
      refine ⟨v, hv.1, ?_⟩
      intro j hj
      simp only [List.length_append, List.length_singleton, List.length_take] at hj
      have htkLen : (a085794First500.take k).length = k := by simp; omega
      by_cases hjk : j < k
      · rw [List.getElem_append_left (by omega), List.getElem_take]
        exact ih j hjk (by omega)
      · have hjeq : j = k := by omega
        subst hjeq
        rw [List.getElem_append_right (by omega)]
        simp [htkLen]
    · by_cases hgt : (a085794First500[k]'hk).val < (v k).val
      · exfalso
        have hle := hv.2 u husf
        rcases hle with rfl | ⟨n, hEqN, hLtN⟩
        · have hu := hupref k hk; rw [hu] at hgt; omega
        · rcases Nat.lt_trichotomy n k with hnk | rfl | hkn
          · have h1 := ih n hnk (by omega)
            have h2 := hupref n (by omega)
            rw [h1, h2] at hLtN; omega
          · have h2 := hupref n hk; rw [h2] at hLtN; omega
          · have h1 := hEqN k hkn
            have h2 := hupref k hk
            rw [h1, h2] at hgt; omega
      · exact Fin.ext (by omega)

/-- **Main Concrete Value Theorem:**
    Our computable function `a085794Computable` agrees with all 500 concrete values of
    `a085794First500` (extending OEIS A085794 well past its 104 published verified values). -/
theorem a085794Computable_eq_first500 :
    ∀ k (hk : k < a085794First500.length),
      a085794Computable k = a085794First500[k]'hk :=
  isA085794_eq_first500 a085794Computable_is_A085794

#print axioms a085794Computable_eq_first500
#print axioms isA085794_eq_first500

end A085794
