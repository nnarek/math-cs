module

public import MathCS.SymmetricRendezvous.MarkovianUpper
public import MathCS.SymmetricRendezvous.UpperCertData
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import MathCS.SymmetricRendezvous.UpperShards.UShardMeta
public import MathCS.SymmetricRendezvous.UpperShards.UShardPN_PP
public import MathCS.SymmetricRendezvous.UpperShards.UShardPN_NN
public import MathCS.SymmetricRendezvous.UpperShards.UShardNP_PP
public import MathCS.SymmetricRendezvous.UpperShards.UShardNP_NN
public import MathCS.SymmetricRendezvous.UpperShards.UShardNN_PP
public import MathCS.SymmetricRendezvous.UpperShards.UShardNN_NN_L
public import MathCS.SymmetricRendezvous.UpperShards.UShardNN_NN_R

/-!
# Assembled `L = 27` Prefix-Trie Upper-Bound Certificate (`4.252753603... < 4.25276`)

Proves the soundness of the pure binary prefix-trie DFS evaluators `evalTriePP` and `evalTrieMP`
in `UpperCertData.lean`, assembles all 8 `decide +kernel` shards (`UpperShards/UShard*.lean`),
verifies that all 5,500 length-27 generator blocks are pairwise distance-preserving (all start
with `+1` so `(+1, -1)` meets at step `1`, all have displacement `-1` so `(+1, +1)` and
`(-1, -1)` preserve separation `2`, and `(-1, +1)` has `0` unmet pairs), and invokes
`MarkovianUpper.symmetricRendezvousValue_le_markov` to deduce unconditionally:

```lean
symmetricRendezvousValue ≤
  ENNReal.ofReal ((17008469277751418912276166 : ℝ) / (3999401532588357324254660 : ℝ))
```

(`≈ 4.252753603048 < 4.252754 < 4.25276`).

Prefix-trie certification strategy inspired by `PALOMAR-2026-12-05-000052`
(`truth-mines/alpern-symmetric-rendezvous@2910f0374225`, `AlpernRendezvous/UpperCert.lean`,
MIT License, Copyright (c) 2026 Toru Tanaka).
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal BigOperators

namespace MathCS.SymmetricRendezvous

section BlockEncoding

/-- Decode the lowest `n` bits of `x` (MSB first: bit `n - 1` is step `0`;
bit `1 ↦ true (+1)`, bit `0 ↦ false (-1)`) into a length-`n` binary step block. -/
def wordToBlock (n x : ℕ) : Fin n → Bool :=
  fun t => ((x / 2 ^ (n - 1 - t.1)) % 2 == 1)

private lemma wordToBlock_succ_castSucc (n x : ℕ) (t : Fin n) :
    wordToBlock (n + 1) x t.castSucc = wordToBlock n (x / 2) t := by
  unfold wordToBlock
  simp only [Fin.val_castSucc]
  have h1 : n + 1 - 1 - t.1 = (n - 1 - t.1) + 1 := by omega
  rw [h1, pow_succ, mul_comm (2 ^ (n - 1 - t.1)) 2, ← Nat.div_div_eq_div_mul]

private lemma wordToBlock_succ_last (n x : ℕ) :
    wordToBlock (n + 1) x (Fin.last n) = (x % 2 == 1) := by
  unfold wordToBlock
  simp only [Fin.val_last]
  have h0 : n + 1 - 1 - n = 0 := by omega
  rw [h0, pow_zero, Nat.div_one]

private lemma prefixIntPos_succ_eq_div2 (n x : ℕ) :
    ∀ k ≤ n, prefixIntPos (wordToBlock (n + 1) x) k =
      prefixIntPos (wordToBlock n (x / 2)) k := by
  intro k hk
  induction k with
  | zero => simp [prefixIntPos]
  | succ k ih =>
    have hkn : k < n := by omega
    have hkn1 : k < n + 1 := by omega
    simp only [prefixIntPos, dite_eq_left hkn, dite_eq_left hkn1]
    rw [ih (by omega)]
    congr 1; congr 1
    exact wordToBlock_succ_castSucc n x ⟨k, hkn⟩

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_beq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
private lemma nat_beq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, nat_beq_true]
private lemma nat_blt_true (a b : ℕ) : Nat.blt a b = true ↔ a < b := Iff.of_eq Nat.blt_eq
private lemma nat_blt_false (a b : ℕ) : Nat.blt a b = false ↔ ¬ a < b := by
  rw [Bool.eq_false_iff, ne_eq, nat_blt_true]

/-- End displacement of `wordToBlock n x` equals `2 * popcountN n x - n`. -/
lemma prefixIntPos_wordToBlock_end (n x : ℕ) :
    prefixIntPos (wordToBlock n x) n = 2 * (popcountN n x : ℤ) - (n : ℤ) := by
  induction n generalizing x with
  | zero => simp [prefixIntPos, popcountN]
  | succ n ih =>
    have hlt : n < n + 1 := Nat.lt_succ_self n
    rw [prefixIntPos, dite_eq_left hlt, prefixIntPos_succ_eq_div2 n x n (le_refl n), ih (x / 2)]
    have hlast : wordToBlock (n + 1) x ⟨n, hlt⟩ = (x % 2 == 1) := wordToBlock_succ_last n x
    rw [hlast]
    simp only [popcountN, nat_add_eq, nat_mod_eq, nat_div_eq]
    have hm := Nat.mod_lt x (by norm_num : 0 < 2)
    by_cases h1 : x % 2 = 1
    · rw [h1]; simp [stepVal]; omega
    · have h0 : x % 2 = 0 := by omega
      rw [h0]; simp [stepVal]; omega

private lemma popcountN_add_mul_pow (d k p s : ℕ) (hs : s < 2 ^ d) :
    popcountN (d + k) (p * 2 ^ d + s) = popcountN d s + popcountN k p := by
  induction d generalizing s with
  | zero =>
    simp only [pow_zero, mul_one, Nat.zero_add, popcountN] at hs ⊢
    have : s = 0 := by omega
    subst this; simp
  | succ d ih =>
    rw [show d + 1 + k = (d + k) + 1 by omega]
    simp only [popcountN, nat_add_eq, nat_mod_eq, nat_div_eq]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    have hmod : (p * 2 ^ (d + 1) + s) % 2 = s % 2 := by
      rw [hpow, show p * (2 * 2 ^ d) = 2 * (p * 2 ^ d) by ring, Nat.mul_add_mod_self_left]
    have hdiv : (p * 2 ^ (d + 1) + s) / 2 = p * 2 ^ d + s / 2 := by
      rw [hpow, show p * (2 * 2 ^ d) = 2 * (p * 2 ^ d) by ring, Nat.mul_add_div (by norm_num)]
    have hs2 : s / 2 < 2 ^ d := by rw [hpow] at hs; omega
    rw [hmod, hdiv, ih (s / 2) hs2]
    omega

lemma checkBucket_spec (reqPlus : ℕ) (entries : List (Nat × Nat))
    (h : checkBucket reqPlus entries = true) :
    ∀ e ∈ entries, 0 < e.2 ∧ e.1 < 2 ^ 24 ∧ popcountN 24 e.1 = reqPlus := by
  induction entries with
  | nil => intro e he; simp at he
  | cons hd tl ih =>
    obtain ⟨suf, w⟩ := hd
    unfold checkBucket at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hw, hs⟩, hp⟩ := hc
    intro e he
    rcases List.mem_cons.mp he with rfl | htl
    · refine ⟨(nat_blt_true 0 w).mp hw, ?_, (nat_beq_true _ _).mp hp⟩
      have : suf < 16777216 := (nat_blt_true suf 16777216).mp hs
      omega
    · exact ih h e htl

end BlockEncoding

section TrieSoundness

private def pairAdd (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.1, a.2 + b.2)

/-- Structural well-formedness invariant for a depth-`d` `BlockTrie`. -/
inductive BlockTrie.Wf : ℕ → BlockTrie → Prop
  | empty {d : ℕ} : BlockTrie.Wf d .empty
  | leaf {w : ℕ} : BlockTrie.Wf 0 (.leaf w)
  | node {d' : ℕ} {l r : BlockTrie} (hl : BlockTrie.Wf d' l) (hr : BlockTrie.Wf d' r) :
      BlockTrie.Wf (d' + 1) (.node (l.weight + r.weight) l r)

/-- Total weight stored in a depth-`d` trie at the leaf addressed by the lowest `d` bits of `x`. -/
def trieMass : ℕ → BlockTrie → ℕ → ℕ
  | _, .empty, _ => 0
  | 0, .leaf w, _ => w
  | 0, .node _ _ _, _ => 0
  | _ + 1, .leaf _, _ => 0
  | d' + 1, .node _ l r, x =>
    if (x / 2 ^ d') % 2 = 1 then trieMass d' l x else trieMass d' r x

private lemma bit_add_pow_self (d' k x : ℕ) (hk : k < d') :
    ((2 ^ d' + x) / 2 ^ k) % 2 = (x / 2 ^ k) % 2 := by
  have hd : 2 ^ d' = 2 ^ k * (2 * 2 ^ (d' - 1 - k)) := by
    rw [← mul_assoc, mul_comm (2 ^ k) 2, mul_assoc, ← pow_add, ← pow_succ']
    congr 1; omega
  rw [hd, Nat.mul_add_div (by positivity : 0 < 2 ^ k), Nat.mul_add_mod_self_left]

private lemma trieMass_add_pow (d' : ℕ) (t : BlockTrie) (x : ℕ) :
    trieMass d' t (2 ^ d' + x) = trieMass d' t x := by
  induction d' generalizing t x with
  | zero => cases t <;> simp [trieMass]
  | succ k ih =>
    cases t with
    | empty => rfl
    | leaf _ => rfl
    | node _ l r =>
      simp only [trieMass]
      rw [bit_add_pow_self (k + 1) k x (Nat.lt_succ_self k)]
      have h2 : 2 ^ (k + 1) + x = 2 ^ k + (2 ^ k + x) := by rw [pow_succ]; ring
      rw [h2]
      split_ifs
      · rw [ih l, ih l]
      · rw [ih r, ih r]

private lemma trieMass_add_mul_pow (d q x : ℕ) (t : BlockTrie) :
    trieMass d t (q * 2 ^ d + x) = trieMass d t x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * 2 ^ d + x = 2 ^ d + (q * 2 ^ d + x) by ring,
      trieMass_add_pow, ih]

private lemma sum_fin_pow_blocks_nat {d : ℕ} (f : Fin (2 ^ (d + 1)) → ℕ) :
    ∑ x : Fin (2 ^ (d + 1)), f x =
      (∑ x : Fin (2 ^ d), f ⟨x.1, by rw [pow_succ]; omega⟩) +
      (∑ x : Fin (2 ^ d), f ⟨2 ^ d + x.1, by rw [pow_succ]; omega⟩) := by
  let g : Fin (2 ^ d + 2 ^ d) → ℕ := fun x => f ⟨x.1, by rw [pow_succ]; omega⟩
  have h : ∑ x : Fin (2 ^ (d + 1)), f x = ∑ x : Fin (2 ^ d + 2 ^ d), g x :=
    Fintype.sum_equiv (finCongr (by rw [pow_succ]; ring)) _ _ fun _ => rfl
  rw [h, Fin.sum_univ_add]
  rfl

private lemma wf_left {d' : ℕ} {t : BlockTrie} (ht : BlockTrie.Wf (d' + 1) t) :
    BlockTrie.Wf d' t.left := by
  cases ht with
  | empty => exact .empty
  | node hl _ => exact hl

private lemma wf_right {d' : ℕ} {t : BlockTrie} (ht : BlockTrie.Wf (d' + 1) t) :
    BlockTrie.Wf d' t.right := by
  cases ht with
  | empty => exact .empty
  | node _ hr => exact hr

private lemma wf_node_natAdd {d' : ℕ} {l r : BlockTrie}
    (hl : BlockTrie.Wf d' l) (hr : BlockTrie.Wf d' r) :
    BlockTrie.Wf (d' + 1) (.node (Nat.add l.weight r.weight) l r) :=
  BlockTrie.Wf.node hl hr

private lemma wf_node_empty_left {d' : ℕ} {r : BlockTrie} (hr : BlockTrie.Wf d' r) :
    BlockTrie.Wf (d' + 1) (.node r.weight .empty r) := by
  simpa [BlockTrie.weight] using BlockTrie.Wf.node (BlockTrie.Wf.empty (d := d')) hr

private lemma wf_node_empty_right {d' : ℕ} {l : BlockTrie} (hl : BlockTrie.Wf d' l) :
    BlockTrie.Wf (d' + 1) (.node l.weight l .empty) := by
  simpa [BlockTrie.weight] using BlockTrie.Wf.node hl (BlockTrie.Wf.empty (d := d'))

private lemma wf_weight_eq_sum {d : ℕ} {t : BlockTrie} (ht : BlockTrie.Wf d t) :
    t.weight = ∑ x : Fin (2 ^ d), trieMass d t x.1 := by
  induction ht with
  | empty => simp [BlockTrie.weight, trieMass]
  | leaf =>
    simp only [BlockTrie.weight]
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by norm_num⟩} := by
      ext x; simp [Fin.ext_iff]
    rw [huniv, Finset.sum_singleton]; rfl
  | @node d' l r hl hr ihl ihr =>
    change l.weight + r.weight = _
    rw [sum_fin_pow_blocks_nat, ihl, ihr, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [trieMass, Nat.div_eq_of_lt x.2, Nat.zero_mod, show (0 : ℕ) ≠ 1 by omega, ite_false]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [trieMass]
      have hd : (2 ^ d' + x.1) / 2 ^ d' = 1 := by
        have := Nat.add_div_left x.1 (by positivity : 0 < 2 ^ d')
        rw [Nat.div_eq_of_lt x.2] at this; omega
      rw [hd]; simp [trieMass_add_pow]

private lemma wf_insert (d bits w : ℕ) {t : BlockTrie} (ht : BlockTrie.Wf d t) :
    BlockTrie.Wf d (BlockTrie.insert d bits w t) := by
  induction d generalizing t with
  | zero =>
    cases t <;> exact .leaf
  | succ d' ih =>
    cases ht with
    | empty =>
      simp only [BlockTrie.insert]
      split_ifs
      · exact wf_node_natAdd (ih .empty) .empty
      · exact wf_node_natAdd .empty (ih .empty)
    | node hl hr =>
      simp only [BlockTrie.insert]
      split_ifs
      · exact wf_node_natAdd (ih hl) hr
      · exact wf_node_natAdd hl (ih hr)

private lemma wf_buildTrie (d : ℕ) (entries : List (Nat × Nat)) :
    BlockTrie.Wf d (buildTrie d entries) := by
  unfold buildTrie
  have hgen : ∀ (es : List (Nat × Nat)) (acc : BlockTrie),
      BlockTrie.Wf d acc →
      BlockTrie.Wf d (es.foldl (fun a e => BlockTrie.insert d e.1 e.2 a) acc) := by
    intro es
    induction es with
    | nil => intro acc ha; exact ha
    | cons hd tl ih => intro acc ha; exact ih _ (wf_insert d hd.1 hd.2 ha)
  exact hgen entries .empty .empty

private lemma wf_rootTrie : BlockTrie.Wf 27 rootTrie := by
  unfold rootTrie
  have hPN : BlockTrie.Wf 24 triePN := wf_buildTrie 24 entriesPN
  have hNP : BlockTrie.Wf 24 trieNP := wf_buildTrie 24 entriesNP
  have hNN : BlockTrie.Wf 24 trieNN := wf_buildTrie 24 entriesNN
  have htPos : BlockTrie.Wf 25 (.node triePN.weight .empty triePN) := wf_node_empty_left hPN
  have htNeg : BlockTrie.Wf 25 (.node (Nat.add trieNP.weight trieNN.weight) trieNP trieNN) :=
    wf_node_natAdd hNP hNN
  have htP : BlockTrie.Wf 26 (.node _ _ _) := wf_node_natAdd htPos htNeg
  exact wf_node_empty_right htP

private lemma trieMass_insert (d bits w x : ℕ) (hx : x < 2 ^ d) (hb : bits < 2 ^ d)
    {t : BlockTrie} (ht : BlockTrie.Wf d t) :
    trieMass d (BlockTrie.insert d bits w t) x =
      trieMass d t x + if x = bits then w else 0 := by
  induction d generalizing t x bits with
  | zero =>
    simp only [pow_zero] at hx hb
    have hx0 : x = 0 := by omega
    have hb0 : bits = 0 := by omega
    subst hx0 hb0
    cases ht with
    | empty => simp [BlockTrie.insert, trieMass]
    | leaf => simp [BlockTrie.insert, trieMass]
  | succ d' ih =>
    have hpd : 0 < 2 ^ d' := by positivity
    have hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [pow_succ, mul_comm]
    have hdiv_x : x / 2 ^ d' = 0 ∨ x / 2 ^ d' = 1 := by
      have hlt : x / 2 ^ d' < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact hx)
      match h : x / 2 ^ d', hlt with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr rfl
    have hdiv_b : bits / 2 ^ d' = 0 ∨ bits / 2 ^ d' = 1 := by
      have hlt : bits / 2 ^ d' < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact hb)
      match h : bits / 2 ^ d', hlt with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr rfl
    have hmod_x : x % 2 ^ d' < 2 ^ d' := Nat.mod_lt x hpd
    have hmod_b : bits % 2 ^ d' < 2 ^ d' := Nat.mod_lt bits hpd
    have hdecomp_x : x = (x / 2 ^ d') * 2 ^ d' + x % 2 ^ d' := by
      have := Nat.div_add_mod x (2 ^ d'); linarith
    have hdecomp_b : bits = (bits / 2 ^ d') * 2 ^ d' + bits % 2 ^ d' := by
      have := Nat.div_add_mod bits (2 ^ d'); linarith
    have hl : BlockTrie.Wf d' t.left := wf_left ht
    have hr : BlockTrie.Wf d' t.right := wf_right ht
    have hmass_t : trieMass (d' + 1) t x =
        if (x / 2 ^ d') % 2 = 1 then trieMass d' t.left x else trieMass d' t.right x := by
      cases ht <;> simp [trieMass, BlockTrie.left, BlockTrie.right]
    have hins_mod : ∀ b u, BlockTrie.insert d' b w u = BlockTrie.insert d' (b % 2 ^ d') w u := by
      intro b u
      clear ih hx hb hpd hpow hdiv_x hdiv_b hmod_x hmod_b hdecomp_x hdecomp_b hl hr hmass_t ht t x bits
      induction d' generalizing b u with
      | zero => cases u <;> rfl
      | succ k ihk =>
        simp only [BlockTrie.insert]
        have hbit : (b / 2 ^ k) % 2 = ((b % 2 ^ (k + 1)) / 2 ^ k) % 2 := by
          have hd := Nat.div_add_mod b (2 ^ (k + 1))
          have hp2 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
          calc (b / 2 ^ k) % 2
              = (((2 ^ (k + 1) * (b / 2 ^ (k + 1)) + b % 2 ^ (k + 1)) / 2 ^ k)) % 2 := by
                rw [hd]
            _ = (((2 ^ k * (2 * (b / 2 ^ (k + 1))) + b % 2 ^ (k + 1)) / 2 ^ k)) % 2 := by
                rw [hp2]; ring_nf
            _ = (2 * (b / 2 ^ (k + 1)) + (b % 2 ^ (k + 1)) / 2 ^ k) % 2 := by
                rw [Nat.mul_add_div (by positivity : 0 < 2 ^ k)]
            _ = ((b % 2 ^ (k + 1)) / 2 ^ k) % 2 := Nat.mul_add_mod_self_left _ _ _
        have hbmod : (b % 2 ^ (k + 1)) % 2 ^ k = b % 2 ^ k := by
          rw [pow_succ]; exact Nat.mod_mul_right_mod b (2 ^ k) 2
        have hins_eq : ∀ v,
            BlockTrie.insert k b w v = BlockTrie.insert k (b % 2 ^ (k + 1)) w v := fun v => by
          rw [ihk b v, ← hbmod, ← ihk (b % 2 ^ (k + 1)) v]
        simp only [nat_pow_eq, nat_div_eq, nat_mod_eq, hbit]
        split_ifs <;> simp only [hins_eq]
    have hstep : trieMass (d' + 1) (BlockTrie.insert (d' + 1) bits w t) x =
        trieMass (d' + 1)
          (if (bits / 2 ^ d') % 2 = 1 then
            let l' := BlockTrie.insert d' bits w t.left
            .node (Nat.add l'.weight t.right.weight) l' t.right
          else
            let r' := BlockTrie.insert d' bits w t.right
            .node (Nat.add t.left.weight r'.weight) t.left r') x := by
      cases ht <;> simp only [BlockTrie.insert, BlockTrie.left, BlockTrie.right,
        nat_pow_eq, nat_div_eq, nat_mod_eq, nat_beq_true]
    rw [hstep, hmass_t]
    rcases hdiv_b with hb0 | hb1 <;> rcases hdiv_x with hx0 | hx1
    · simp only [hb0, hx0, zero_mul, zero_add] at hdecomp_x hdecomp_b
      simp only [hb0, hx0, Nat.zero_mod, show (0 : ℕ) ≠ 1 by omega, ite_false, trieMass]
      rw [hins_mod]
      have hx' : x < 2 ^ d' := by omega
      have hb' : bits < 2 ^ d' := by omega
      rw [Nat.mod_eq_of_lt hb']
      exact ih bits x hx' hb' hr
    · simp only [hb0, hx1, zero_mul, one_mul, zero_add] at hdecomp_x hdecomp_b
      simp only [hb0, hx1, Nat.zero_mod, Nat.one_mod, show (0 : ℕ) ≠ 1 by omega,
        ite_false, ite_true, trieMass]
      rw [ite_eq_right (by omega), add_zero]
    · simp only [hb1, hx0, zero_mul, one_mul, zero_add] at hdecomp_x hdecomp_b
      simp only [hb1, hx0, Nat.zero_mod, Nat.one_mod, show (0 : ℕ) ≠ 1 by omega,
        ite_true, ite_false, trieMass]
      rw [ite_eq_right (by omega), add_zero]
    · simp only [hb1, hx1, one_mul] at hdecomp_x hdecomp_b
      simp only [hb1, hx1, Nat.one_mod, ite_true, trieMass]
      rw [hins_mod, hdecomp_x, trieMass_add_pow, trieMass_add_pow,
        ih (bits % 2 ^ d') (x % 2 ^ d') hmod_x hmod_b hl]
      congr 1
      have hiff : (x % 2 ^ d' = bits % 2 ^ d') ↔ (2 ^ d' + x % 2 ^ d' = bits) := by omega
      by_cases he : x % 2 ^ d' = bits % 2 ^ d'
      · rw [ite_eq_left he, ite_eq_left (hiff.mp he)]
      · rw [ite_eq_right he, ite_eq_right (fun h => he (hiff.mpr h))]

private lemma sum_trieMass_foldl (d : ℕ) (entries : List (Nat × Nat))
    (hlt : ∀ e ∈ entries, e.1 < 2 ^ d) (t0 : BlockTrie) (ht0 : BlockTrie.Wf d t0)
    (f : ℕ → ℕ) :
    ∑ x : Fin (2 ^ d),
        trieMass d (entries.foldl (fun acc e => BlockTrie.insert d e.1 e.2 acc) t0) x.1 * f x.1 =
      (∑ x : Fin (2 ^ d), trieMass d t0 x.1 * f x.1) +
      (entries.map (fun e => e.2 * f e.1)).sum := by
  induction entries generalizing t0 with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hhd : hd.1 < 2 ^ d := hlt hd List.mem_cons_self
    have htl : ∀ e ∈ tl, e.1 < 2 ^ d := fun e he => hlt e (List.mem_cons_of_mem _ he)
    rw [ih htl _ (wf_insert d hd.1 hd.2 ht0)]
    have hstep :
        ∑ x : Fin (2 ^ d), trieMass d (BlockTrie.insert d hd.1 hd.2 t0) x.1 * f x.1 =
          (∑ x : Fin (2 ^ d), trieMass d t0 x.1 * f x.1) + hd.2 * f hd.1 := by
      have hpt : ∀ x : Fin (2 ^ d),
          trieMass d (BlockTrie.insert d hd.1 hd.2 t0) x.1 * f x.1 =
            trieMass d t0 x.1 * f x.1 + if x = ⟨hd.1, hhd⟩ then hd.2 * f hd.1 else 0 := by
        intro x
        rw [trieMass_insert d hd.1 hd.2 x.1 x.2 hhd ht0, add_mul]
        congr 1
        by_cases he : x = ⟨hd.1, hhd⟩
        · subst he; simp
        · have hv : x.1 ≠ hd.1 := fun h => he (Fin.ext h)
          simp [he, hv]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega

private lemma sum_trieMass_buildTrie (d : ℕ) (entries : List (Nat × Nat))
    (hlt : ∀ e ∈ entries, e.1 < 2 ^ d) (f : ℕ → ℕ) :
    ∑ x : Fin (2 ^ d), trieMass d (buildTrie d entries) x.1 * f x.1 =
      (entries.map (fun e => e.2 * f e.1)).sum := by
  unfold buildTrie
  rw [sum_trieMass_foldl d entries hlt .empty .empty f]
  simp [trieMass]

/-- Single-pair reference recursion matching `evalTriePP`. -/
def pairEvalPP : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | d, g, t, x, y =>
    if g = 0 then (t, 0)
    else match d with
      | 0 => (t, 1)
      | d' + 1 =>
        let bx := (x / 2 ^ d') % 2
        let by_ := (y / 2 ^ d') % 2
        let g' := if bx = 1 then (if by_ = 1 then g else g - 2)
                  else (if by_ = 1 then g + 2 else g)
        pairEvalPP d' g' (t + 1) x y

/-- Single-pair reference recursion matching `evalTrieMP`. -/
def pairEvalMP : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | d, g, t, x, y =>
    if g = 0 then (t, 0)
    else match d with
      | 0 => (t, 1)
      | d' + 1 =>
        let bx := (x / 2 ^ d') % 2
        let by_ := (y / 2 ^ d') % 2
        let g' := if bx = 1 then (if by_ = 1 then g + 2 else g)
                  else (if by_ = 1 then g else g - 2)
        pairEvalMP d' g' (t + 1) x y

private lemma pairEvalPP_of_lt (d g t x y : ℕ) (h : 2 * d < g) :
    pairEvalPP d g t x y = (t + d, 1) := by
  induction d generalizing g t with
  | zero => rw [pairEvalPP, ite_eq_right (by omega)]; simp
  | succ d' ih =>
    rw [pairEvalPP, ite_eq_right (by omega)]
    dsimp only []
    split_ifs <;> rw [ih _ _ (by omega)] <;> congr 1 <;> omega

private lemma pairEvalMP_of_lt (d g t x y : ℕ) (h : 2 * d < g) :
    pairEvalMP d g t x y = (t + d, 1) := by
  induction d generalizing g t with
  | zero => rw [pairEvalMP, ite_eq_right (by omega)]; simp
  | succ d' ih =>
    rw [pairEvalMP, ite_eq_right (by omega)]
    dsimp only []
    split_ifs <;> rw [ih _ _ (by omega)] <;> congr 1 <;> omega

private lemma pairEvalPP_add_pow (d g t x y : ℕ) :
    pairEvalPP d g t (2 ^ d + x) y = pairEvalPP d g t x y ∧
    pairEvalPP d g t x (2 ^ d + y) = pairEvalPP d g t x y := by
  induction d generalizing g t x y with
  | zero => simp [pairEvalPP]
  | succ k ih =>
    constructor
    · rw [pairEvalPP, pairEvalPP]
      by_cases hg : g = 0
      · simp [hg]
      · simp only [hg, ite_false]
        rw [bit_add_pow_self (k + 1) k x (Nat.lt_succ_self k),
          show 2 ^ (k + 1) + x = 2 ^ k + (2 ^ k + x) by rw [pow_succ]; ring]
        rw [(ih _ _ _ _).1, (ih _ _ _ _).1]
    · rw [pairEvalPP, pairEvalPP]
      by_cases hg : g = 0
      · simp [hg]
      · simp only [hg, ite_false]
        rw [bit_add_pow_self (k + 1) k y (Nat.lt_succ_self k),
          show 2 ^ (k + 1) + y = 2 ^ k + (2 ^ k + y) by rw [pow_succ]; ring]
        rw [(ih _ _ _ _).2, (ih _ _ _ _).2]

private lemma pairEvalMP_add_pow (d g t x y : ℕ) :
    pairEvalMP d g t (2 ^ d + x) y = pairEvalMP d g t x y ∧
    pairEvalMP d g t x (2 ^ d + y) = pairEvalMP d g t x y := by
  induction d generalizing g t x y with
  | zero => simp [pairEvalMP]
  | succ k ih =>
    constructor
    · rw [pairEvalMP, pairEvalMP]
      by_cases hg : g = 0
      · simp [hg]
      · simp only [hg, ite_false]
        rw [bit_add_pow_self (k + 1) k x (Nat.lt_succ_self k),
          show 2 ^ (k + 1) + x = 2 ^ k + (2 ^ k + x) by rw [pow_succ]; ring]
        rw [(ih _ _ _ _).1, (ih _ _ _ _).1]
    · rw [pairEvalMP, pairEvalMP]
      by_cases hg : g = 0
      · simp [hg]
      · simp only [hg, ite_false]
        rw [bit_add_pow_self (k + 1) k y (Nat.lt_succ_self k),
          show 2 ^ (k + 1) + y = 2 ^ k + (2 ^ k + y) by rw [pow_succ]; ring]
        rw [(ih _ _ _ _).2, (ih _ _ _ _).2]

private lemma evalTriePP_zero (d t : ℕ) (u v : BlockTrie) :
    evalTriePP d 0 t u v = (u.weight * v.weight * t, 0) := by
  have h0 : Nat.beq 0 0 = true := rfl
  cases u <;> cases v <;>
    (conv_lhs => unfold evalTriePP) <;>
    simp only [BlockTrie.weight, h0, ite_true, nat_mul_eq, zero_mul, mul_zero]

private lemma evalTriePP_empty_left (d g t : ℕ) (v : BlockTrie) :
    evalTriePP d g t .empty v = (0, 0) := by
  cases v <;> simp [evalTriePP]

private lemma evalTriePP_empty_right (d g t : ℕ) (u : BlockTrie) :
    evalTriePP d g t u .empty = (0, 0) := by
  cases u <;> simp [evalTriePP]

private lemma evalTrieMP_empty_left (d g t : ℕ) (v : BlockTrie) :
    evalTrieMP d g t .empty v = (0, 0) := by
  cases v <;> simp [evalTrieMP]

private lemma evalTrieMP_empty_right (d g t : ℕ) (u : BlockTrie) :
    evalTrieMP d g t u .empty = (0, 0) := by
  cases u <;> simp [evalTrieMP]

private lemma evalTriePP_step (d' g t : ℕ) (hg : 0 < g) (hle : g ≤ 2 * (d' + 1))
    {u v : BlockTrie} (hu : BlockTrie.Wf (d' + 1) u) (hv : BlockTrie.Wf (d' + 1) v) :
    evalTriePP (d' + 1) g t u v =
      pairAdd (pairAdd (pairAdd
        (evalTriePP d' g (t + 1) u.left v.left)
        (evalTriePP d' (g - 2) (t + 1) u.left v.right))
        (evalTriePP d' (g + 2) (t + 1) u.right v.left))
        (evalTriePP d' g (t + 1) u.right v.right) := by
  cases hu with
  | empty => simp [BlockTrie.left, BlockTrie.right, evalTriePP_empty_left, pairAdd]
  | node hul hur =>
    cases hv with
    | empty => simp [BlockTrie.left, BlockTrie.right, evalTriePP_empty_right, pairAdd]
    | node hvl hvr =>
      conv_lhs => unfold evalTriePP
      have h1 : Nat.beq g 0 = false := (nat_beq_false g 0).mpr (by omega)
      have h2 : Nat.beq (d' + 1) 0 = false := (nat_beq_false (d' + 1) 0).mpr (by omega)
      have h3 : Nat.blt (Nat.mul 2 (d' + 1)) g = false :=
        (nat_blt_false _ _).mpr (by rw [nat_mul_eq]; omega)
      simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ite_false,
        BlockTrie.left, BlockTrie.right, pairAdd, nat_add_eq, nat_sub_eq]

private lemma evalTrieMP_step (d' g t : ℕ) (hg : 0 < g) (hle : g ≤ 2 * (d' + 1))
    {u v : BlockTrie} (hu : BlockTrie.Wf (d' + 1) u) (hv : BlockTrie.Wf (d' + 1) v) :
    evalTrieMP (d' + 1) g t u v =
      pairAdd (pairAdd (pairAdd
        (evalTrieMP d' (g + 2) (t + 1) u.left v.left)
        (evalTrieMP d' g (t + 1) u.left v.right))
        (evalTrieMP d' g (t + 1) u.right v.left))
        (evalTrieMP d' (g - 2) (t + 1) u.right v.right) := by
  cases hu with
  | empty => simp [BlockTrie.left, BlockTrie.right, evalTrieMP_empty_left, pairAdd]
  | node hul hur =>
    cases hv with
    | empty => simp [BlockTrie.left, BlockTrie.right, evalTrieMP_empty_right, pairAdd]
    | node hvl hvr =>
      conv_lhs => unfold evalTrieMP
      have h1 : Nat.beq g 0 = false := (nat_beq_false g 0).mpr (by omega)
      have h2 : Nat.beq (d' + 1) 0 = false := (nat_beq_false (d' + 1) 0).mpr (by omega)
      have h3 : Nat.blt (Nat.mul 2 (d' + 1)) g = false :=
        (nat_blt_false _ _).mpr (by rw [nat_mul_eq]; omega)
      simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ite_false,
        BlockTrie.left, BlockTrie.right, pairAdd, nat_add_eq, nat_sub_eq]

private lemma sum_prod_const_nat {d : ℕ} {u v : BlockTrie}
    (hu : BlockTrie.Wf d u) (hv : BlockTrie.Wf d v) (c : ℕ) :
    ∑ x : Fin (2 ^ d), ∑ y : Fin (2 ^ d), trieMass d u x.1 * trieMass d v y.1 * c =
      u.weight * v.weight * c := by
  rw [wf_weight_eq_sum hu, wf_weight_eq_sum hv, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm

/-- Exact soundness of `evalTriePP` against `pairEvalPP` on all well-formed tries. -/
theorem evalTriePP_sound (d g t : ℕ) {u v : BlockTrie}
    (hu : BlockTrie.Wf d u) (hv : BlockTrie.Wf d v) :
    evalTriePP d g t u v =
      (∑ x : Fin (2 ^ d), ∑ y : Fin (2 ^ d),
          trieMass d u x.1 * trieMass d v y.1 * (pairEvalPP d g t x.1 y.1).1,
       ∑ x : Fin (2 ^ d), ∑ y : Fin (2 ^ d),
          trieMass d u x.1 * trieMass d v y.1 * (pairEvalPP d g t x.1 y.1).2) := by
  induction d generalizing g t u v with
  | zero =>
    by_cases hg : g = 0
    · subst hg
      rw [evalTriePP_zero]
      simp only [pairEvalPP, ite_true, Prod.mk.injEq]
      exact ⟨(sum_prod_const_nat hu hv t).symm, by simp⟩
    · have hlt : 2 * 0 < g := by omega
      have h0 : Nat.beq 0 0 = true := rfl
      have hbeq : Nat.beq g 0 = false := (nat_beq_false g 0).mpr hg
      have hev : evalTriePP 0 g t u v = (u.weight * v.weight * t, u.weight * v.weight) := by
        cases u <;> cases v <;>
          (conv_lhs => unfold evalTriePP) <;>
          simp only [BlockTrie.weight, hbeq, h0, Bool.true_or, Bool.false_eq_true, ite_false,
            ite_true, nat_mul_eq, nat_add_eq, zero_mul, mul_zero, add_zero]
      rw [hev]
      simp only [pairEvalPP_of_lt 0 g t _ _ hlt, add_zero, Prod.mk.injEq]
      exact ⟨(sum_prod_const_nat hu hv t).symm, by simpa using (sum_prod_const_nat hu hv 1).symm⟩
  | succ d' ih =>
    by_cases hg : g = 0
    · subst hg
      rw [evalTriePP_zero]
      simp only [pairEvalPP, ite_true, Prod.mk.injEq]
      exact ⟨(sum_prod_const_nat hu hv t).symm, by simp⟩
    · by_cases hprune : 2 * (d' + 1) < g
      · have hbeq : Nat.beq g 0 = false := (nat_beq_false g 0).mpr hg
        have hblt : (2 * (d' + 1)).blt g = true := (nat_blt_true _ _).mpr hprune
        have hev : evalTriePP (d' + 1) g t u v =
            (u.weight * v.weight * (t + (d' + 1)), u.weight * v.weight) := by
          cases u <;> cases v <;>
            (conv_lhs => unfold evalTriePP) <;>
            simp only [BlockTrie.weight, hbeq, nat_mul_eq, hblt, Bool.or_true, Bool.false_eq_true,
              ite_false, ite_true, nat_add_eq, zero_mul, mul_zero]
        rw [hev]
        simp only [pairEvalPP_of_lt (d' + 1) g t _ _ hprune, Prod.mk.injEq]
        exact ⟨(sum_prod_const_nat hu hv _).symm, by simpa using (sum_prod_const_nat hu hv 1).symm⟩
      · rw [evalTriePP_step d' g t (by omega) (by omega) hu hv]
        rw [ih g (t + 1) (wf_left hu) (wf_left hv),
            ih (g - 2) (t + 1) (wf_left hu) (wf_right hv),
            ih (g + 2) (t + 1) (wf_right hu) (wf_left hv),
            ih g (t + 1) (wf_right hu) (wf_right hv)]
        have hsplit : ∀ (proj : ℕ × ℕ → ℕ),
            (∑ x : Fin (2 ^ (d' + 1)), ∑ y : Fin (2 ^ (d' + 1)),
              trieMass (d' + 1) u x.1 * trieMass (d' + 1) v y.1 *
                proj (pairEvalPP (d' + 1) g t x.1 y.1)) =
            (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass d' u.left x.1 * trieMass d' v.left y.1 *
                proj (pairEvalPP d' g (t + 1) x.1 y.1)) +
            (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass d' u.left x.1 * trieMass d' v.right y.1 *
                proj (pairEvalPP d' (g - 2) (t + 1) x.1 y.1)) +
            (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass d' u.right x.1 * trieMass d' v.left y.1 *
                proj (pairEvalPP d' (g + 2) (t + 1) x.1 y.1)) +
            (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass d' u.right x.1 * trieMass d' v.right y.1 *
                proj (pairEvalPP d' g (t + 1) x.1 y.1)) := by
          intro proj
          have hdiv0 : ∀ z : Fin (2 ^ d'), (z.1 / 2 ^ d') % 2 = 0 := fun z => by
            rw [Nat.div_eq_of_lt z.2, Nat.zero_mod]
          have hdiv1 : ∀ z : Fin (2 ^ d'), ((2 ^ d' + z.1) / 2 ^ d') % 2 = 1 := fun z => by
            have := Nat.add_div_left z.1 (by positivity : 0 < 2 ^ d')
            rw [Nat.div_eq_of_lt z.2] at this; omega
          have hm_l : ∀ (w : BlockTrie) (hw : BlockTrie.Wf (d' + 1) w) (z : Fin (2 ^ d')),
              trieMass (d' + 1) w (2 ^ d' + z.1) = trieMass d' w.left z.1 := by
            intro w hw z
            cases hw <;> simp only [trieMass, BlockTrie.left, hdiv1 z, ite_true, trieMass_add_pow]
          have hm_r : ∀ (w : BlockTrie) (hw : BlockTrie.Wf (d' + 1) w) (z : Fin (2 ^ d')),
              trieMass (d' + 1) w z.1 = trieMass d' w.right z.1 := by
            intro w hw z
            cases hw <;> simp only [trieMass, BlockTrie.right, hdiv0 z,
              show (0 : ℕ) ≠ 1 by omega, ite_false]
          rw [sum_fin_pow_blocks_nat]
          simp_rw [sum_fin_pow_blocks_nat, Finset.sum_add_distrib]
          have hRR : (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass (d' + 1) u x.1 * trieMass (d' + 1) v y.1 *
                proj (pairEvalPP (d' + 1) g t x.1 y.1)) =
              ∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
                trieMass d' u.right x.1 * trieMass d' v.right y.1 *
                  proj (pairEvalPP d' g (t + 1) x.1 y.1) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [hm_r u hu x, hm_r v hv y, pairEvalPP, ite_eq_right hg]
              simp only [hdiv0 x, hdiv0 y, show (0 : ℕ) ≠ 1 by omega, ite_false]
          have hRL : (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass (d' + 1) u x.1 * trieMass (d' + 1) v (2 ^ d' + y.1) *
                proj (pairEvalPP (d' + 1) g t x.1 (2 ^ d' + y.1))) =
              ∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
                trieMass d' u.right x.1 * trieMass d' v.left y.1 *
                  proj (pairEvalPP d' (g + 2) (t + 1) x.1 y.1) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [hm_r u hu x, hm_l v hv y, pairEvalPP, ite_eq_right hg]
              simp only [hdiv0 x, hdiv1 y, show (0 : ℕ) ≠ 1 by omega, ite_false, ite_true,
                (pairEvalPP_add_pow d' (g + 2) (t + 1) x.1 y.1).2]
          have hLR : (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass (d' + 1) u (2 ^ d' + x.1) * trieMass (d' + 1) v y.1 *
                proj (pairEvalPP (d' + 1) g t (2 ^ d' + x.1) y.1)) =
              ∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
                trieMass d' u.left x.1 * trieMass d' v.right y.1 *
                  proj (pairEvalPP d' (g - 2) (t + 1) x.1 y.1) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [hm_l u hu x, hm_r v hv y, pairEvalPP, ite_eq_right hg]
              simp only [hdiv1 x, hdiv0 y, show (0 : ℕ) ≠ 1 by omega, ite_true, ite_false,
                (pairEvalPP_add_pow d' (g - 2) (t + 1) x.1 y.1).1]
          have hLL : (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass (d' + 1) u (2 ^ d' + x.1) * trieMass (d' + 1) v (2 ^ d' + y.1) *
                proj (pairEvalPP (d' + 1) g t (2 ^ d' + x.1) (2 ^ d' + y.1))) =
              ∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
                trieMass d' u.left x.1 * trieMass d' v.left y.1 *
                  proj (pairEvalPP d' g (t + 1) x.1 y.1) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [hm_l u hu x, hm_l v hv y, pairEvalPP, ite_eq_right hg]
              simp only [hdiv1 x, hdiv1 y, ite_true]
              rw [(pairEvalPP_add_pow d' g (t + 1) x.1 (2 ^ d' + y.1)).1,
                  (pairEvalPP_add_pow d' g (t + 1) x.1 y.1).2]
          rw [hRR, hRL, hLR, hLL]; omega
        ext
        · dsimp only [pairAdd]; rw [hsplit Prod.fst]
        · dsimp only [pairAdd]; rw [hsplit Prod.snd]

/-- Exact soundness of `evalTrieMP` against `pairEvalMP` on all well-formed tries. -/
theorem evalTrieMP_sound (d g t : ℕ) {u v : BlockTrie}
    (hu : BlockTrie.Wf d u) (hv : BlockTrie.Wf d v) :
    evalTrieMP d g t u v =
      (∑ x : Fin (2 ^ d), ∑ y : Fin (2 ^ d),
          trieMass d u x.1 * trieMass d v y.1 * (pairEvalMP d g t x.1 y.1).1,
       ∑ x : Fin (2 ^ d), ∑ y : Fin (2 ^ d),
          trieMass d u x.1 * trieMass d v y.1 * (pairEvalMP d g t x.1 y.1).2) := by
  induction d generalizing g t u v with
  | zero =>
    by_cases hg : g = 0
    · subst hg
      have h0 : Nat.beq 0 0 = true := rfl
      have hev : evalTrieMP 0 0 t u v = (u.weight * v.weight * t, 0) := by
        cases u <;> cases v <;>
          (conv_lhs => unfold evalTrieMP) <;>
          simp only [BlockTrie.weight, h0, ite_true, nat_mul_eq, zero_mul, mul_zero]
      rw [hev]
      simp only [pairEvalMP, ite_true, Prod.mk.injEq]
      exact ⟨(sum_prod_const_nat hu hv t).symm, by simp⟩
    · have hlt : 2 * 0 < g := by omega
      have h0 : Nat.beq 0 0 = true := rfl
      have hbeq : Nat.beq g 0 = false := (nat_beq_false g 0).mpr hg
      have hev : evalTrieMP 0 g t u v = (u.weight * v.weight * t, u.weight * v.weight) := by
        cases u <;> cases v <;>
          (conv_lhs => unfold evalTrieMP) <;>
          simp only [BlockTrie.weight, hbeq, h0, Bool.true_or, Bool.false_eq_true, ite_false,
            ite_true, nat_mul_eq, nat_add_eq, zero_mul, mul_zero, add_zero]
      rw [hev]
      simp only [pairEvalMP_of_lt 0 g t _ _ hlt, add_zero, Prod.mk.injEq]
      exact ⟨(sum_prod_const_nat hu hv t).symm, by simpa using (sum_prod_const_nat hu hv 1).symm⟩
  | succ d' ih =>
    by_cases hg : g = 0
    · subst hg
      have h0 : Nat.beq 0 0 = true := rfl
      have hev : evalTrieMP (d' + 1) 0 t u v = (u.weight * v.weight * t, 0) := by
        cases u <;> cases v <;>
          (conv_lhs => unfold evalTrieMP) <;>
          simp only [BlockTrie.weight, h0, ite_true, nat_mul_eq, zero_mul, mul_zero]
      rw [hev]
      simp only [pairEvalMP, ite_true, Prod.mk.injEq]
      exact ⟨(sum_prod_const_nat hu hv t).symm, by simp⟩
    · by_cases hprune : 2 * (d' + 1) < g
      · have hbeq : Nat.beq g 0 = false := (nat_beq_false g 0).mpr hg
        have hblt : (2 * (d' + 1)).blt g = true := (nat_blt_true _ _).mpr hprune
        have hev : evalTrieMP (d' + 1) g t u v =
            (u.weight * v.weight * (t + (d' + 1)), u.weight * v.weight) := by
          cases u <;> cases v <;>
            (conv_lhs => unfold evalTrieMP) <;>
            simp only [BlockTrie.weight, hbeq, nat_mul_eq, hblt, Bool.or_true, Bool.false_eq_true,
              ite_false, ite_true, nat_add_eq, zero_mul, mul_zero]
        rw [hev]
        simp only [pairEvalMP_of_lt (d' + 1) g t _ _ hprune, Prod.mk.injEq]
        exact ⟨(sum_prod_const_nat hu hv _).symm, by simpa using (sum_prod_const_nat hu hv 1).symm⟩
      · rw [evalTrieMP_step d' g t (by omega) (by omega) hu hv]
        rw [ih (g + 2) (t + 1) (wf_left hu) (wf_left hv),
            ih g (t + 1) (wf_left hu) (wf_right hv),
            ih g (t + 1) (wf_right hu) (wf_left hv),
            ih (g - 2) (t + 1) (wf_right hu) (wf_right hv)]
        have hsplit : ∀ (proj : ℕ × ℕ → ℕ),
            (∑ x : Fin (2 ^ (d' + 1)), ∑ y : Fin (2 ^ (d' + 1)),
              trieMass (d' + 1) u x.1 * trieMass (d' + 1) v y.1 *
                proj (pairEvalMP (d' + 1) g t x.1 y.1)) =
            (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass d' u.left x.1 * trieMass d' v.left y.1 *
                proj (pairEvalMP d' (g + 2) (t + 1) x.1 y.1)) +
            (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass d' u.left x.1 * trieMass d' v.right y.1 *
                proj (pairEvalMP d' g (t + 1) x.1 y.1)) +
            (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass d' u.right x.1 * trieMass d' v.left y.1 *
                proj (pairEvalMP d' g (t + 1) x.1 y.1)) +
            (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass d' u.right x.1 * trieMass d' v.right y.1 *
                proj (pairEvalMP d' (g - 2) (t + 1) x.1 y.1)) := by
          intro proj
          have hdiv0 : ∀ z : Fin (2 ^ d'), (z.1 / 2 ^ d') % 2 = 0 := fun z => by
            rw [Nat.div_eq_of_lt z.2, Nat.zero_mod]
          have hdiv1 : ∀ z : Fin (2 ^ d'), ((2 ^ d' + z.1) / 2 ^ d') % 2 = 1 := fun z => by
            have := Nat.add_div_left z.1 (by positivity : 0 < 2 ^ d')
            rw [Nat.div_eq_of_lt z.2] at this; omega
          have hm_l : ∀ (w : BlockTrie) (hw : BlockTrie.Wf (d' + 1) w) (z : Fin (2 ^ d')),
              trieMass (d' + 1) w (2 ^ d' + z.1) = trieMass d' w.left z.1 := by
            intro w hw z
            cases hw <;> simp only [trieMass, BlockTrie.left, hdiv1 z, ite_true, trieMass_add_pow]
          have hm_r : ∀ (w : BlockTrie) (hw : BlockTrie.Wf (d' + 1) w) (z : Fin (2 ^ d')),
              trieMass (d' + 1) w z.1 = trieMass d' w.right z.1 := by
            intro w hw z
            cases hw <;> simp only [trieMass, BlockTrie.right, hdiv0 z,
              show (0 : ℕ) ≠ 1 by omega, ite_false]
          rw [sum_fin_pow_blocks_nat]
          simp_rw [sum_fin_pow_blocks_nat, Finset.sum_add_distrib]
          have hRR : (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass (d' + 1) u x.1 * trieMass (d' + 1) v y.1 *
                proj (pairEvalMP (d' + 1) g t x.1 y.1)) =
              ∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
                trieMass d' u.right x.1 * trieMass d' v.right y.1 *
                  proj (pairEvalMP d' (g - 2) (t + 1) x.1 y.1) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [hm_r u hu x, hm_r v hv y, pairEvalMP, ite_eq_right hg]
              simp only [hdiv0 x, hdiv0 y, show (0 : ℕ) ≠ 1 by omega, ite_false]
          have hRL : (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass (d' + 1) u x.1 * trieMass (d' + 1) v (2 ^ d' + y.1) *
                proj (pairEvalMP (d' + 1) g t x.1 (2 ^ d' + y.1))) =
              ∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
                trieMass d' u.right x.1 * trieMass d' v.left y.1 *
                  proj (pairEvalMP d' g (t + 1) x.1 y.1) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [hm_r u hu x, hm_l v hv y, pairEvalMP, ite_eq_right hg]
              simp only [hdiv0 x, hdiv1 y, show (0 : ℕ) ≠ 1 by omega, ite_false, ite_true,
                (pairEvalMP_add_pow d' g (t + 1) x.1 y.1).2]
          have hLR : (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass (d' + 1) u (2 ^ d' + x.1) * trieMass (d' + 1) v y.1 *
                proj (pairEvalMP (d' + 1) g t (2 ^ d' + x.1) y.1)) =
              ∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
                trieMass d' u.left x.1 * trieMass d' v.right y.1 *
                  proj (pairEvalMP d' g (t + 1) x.1 y.1) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [hm_l u hu x, hm_r v hv y, pairEvalMP, ite_eq_right hg]
              simp only [hdiv1 x, hdiv0 y, show (0 : ℕ) ≠ 1 by omega, ite_true, ite_false,
                (pairEvalMP_add_pow d' g (t + 1) x.1 y.1).1]
          have hLL : (∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
              trieMass (d' + 1) u (2 ^ d' + x.1) * trieMass (d' + 1) v (2 ^ d' + y.1) *
                proj (pairEvalMP (d' + 1) g t (2 ^ d' + x.1) (2 ^ d' + y.1))) =
              ∑ x : Fin (2 ^ d'), ∑ y : Fin (2 ^ d'),
                trieMass d' u.left x.1 * trieMass d' v.left y.1 *
                  proj (pairEvalMP d' (g + 2) (t + 1) x.1 y.1) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              rw [hm_l u hu x, hm_l v hv y, pairEvalMP, ite_eq_right hg]
              simp only [hdiv1 x, hdiv1 y, ite_true]
              rw [(pairEvalMP_add_pow d' (g + 2) (t + 1) x.1 (2 ^ d' + y.1)).1,
                  (pairEvalMP_add_pow d' (g + 2) (t + 1) x.1 y.1).2]
          rw [hRR, hRL, hLR, hLL]; omega
        ext
        · dsimp only [pairAdd]; rw [hsplit Prod.fst]
        · dsimp only [pairAdd]; rw [hsplit Prod.snd]

/-- Match `pairEvalPP` to `blockOutcomeAux n 1 1`. -/
lemma pairEvalPP_eq_blockOutcomeAux (n d g t x y : ℕ)
    (hdt : d + t = n) (hg : 0 < g) (hev : g % 2 = 0)
    (hsep : (g : ℤ) = 2 + prefixIntPos (wordToBlock n y) t - prefixIntPos (wordToBlock n x) t) :
    pairEvalPP d g t x y = blockOutcomeAux n 1 1 (wordToBlock n x) (wordToBlock n y) t := by
  induction d generalizing g t with
  | zero =>
    have htn : t = n := by omega
    subst htn
    rw [pairEvalPP, ite_eq_right (by omega), blockOutcomeAux, ite_eq_right (lt_irrefl t)]
  | succ d' ih =>
    have hlt : t < n := by omega
    have hidx : n - 1 - t = d' := by omega
    have hgx : stepVal (wordToBlock n x ⟨t, hlt⟩) =
        if (x / 2 ^ d') % 2 = 1 then 1 else -1 := by
      unfold wordToBlock stepVal; rw [hidx]
      by_cases h : (x / 2 ^ d') % 2 = 1 <;> simp [h]
    have hgy : stepVal (wordToBlock n y ⟨t, hlt⟩) =
        if (y / 2 ^ d') % 2 = 1 then 1 else -1 := by
      unfold wordToBlock stepVal; rw [hidx]
      by_cases h : (y / 2 ^ d') % 2 = 1 <;> simp [h]
    have hg2 : 2 ≤ g := by omega
    have hx1 : prefixIntPos (wordToBlock n x) (t + 1) =
        prefixIntPos (wordToBlock n x) t + (if (x / 2 ^ d') % 2 = 1 then 1 else -1) := by
      rw [prefixIntPos, dite_eq_left hlt, hgx]
    have hy1 : prefixIntPos (wordToBlock n y) (t + 1) =
        prefixIntPos (wordToBlock n y) t + (if (y / 2 ^ d') % 2 = 1 then 1 else -1) := by
      rw [prefixIntPos, dite_eq_left hlt, hgy]
    rw [pairEvalPP, ite_eq_right (by omega), blockOutcomeAux, ite_eq_left hlt]
    simp only [hx1, hy1]
    set bx := (x / 2 ^ d') % 2
    set by_ := (y / 2 ^ d') % 2
    by_cases hbx : bx = 1 <;> by_cases hby : by_ = 1
    · simp only [hbx, hby, ite_true] at hx1 hy1 ⊢
      rw [ite_eq_right (by omega)]
      exact ih g (t + 1) (by omega) hg hev (by omega)
    · simp only [hbx, hby, ite_true, ite_false] at hx1 hy1 ⊢
      by_cases heq2 : g = 2
      · rw [ite_eq_left (by omega), heq2, pairEvalPP.eq_def]; simp
      · rw [ite_eq_right (by omega)]
        exact ih (g - 2) (t + 1) (by omega) (by omega) (by omega) (by omega)
    · simp only [hbx, hby, ite_false, ite_true] at hx1 hy1 ⊢
      rw [ite_eq_right (by omega)]
      exact ih (g + 2) (t + 1) (by omega) (by omega) (by omega) (by omega)
    · simp only [hbx, hby, ite_false] at hx1 hy1 ⊢
      rw [ite_eq_right (by omega)]
      exact ih g (t + 1) (by omega) hg hev (by omega)

/-- Match `pairEvalMP` to `blockOutcomeAux n (-1) 1`. -/
lemma pairEvalMP_eq_blockOutcomeAux (n d g t x y : ℕ)
    (hdt : d + t = n) (hg : 0 < g) (hev : g % 2 = 0)
    (hsep : (g : ℤ) = 2 + prefixIntPos (wordToBlock n y) t + prefixIntPos (wordToBlock n x) t) :
    pairEvalMP d g t x y = blockOutcomeAux n (-1) 1 (wordToBlock n x) (wordToBlock n y) t := by
  induction d generalizing g t with
  | zero =>
    have htn : t = n := by omega
    subst htn
    rw [pairEvalMP, ite_eq_right (by omega), blockOutcomeAux, ite_eq_right (lt_irrefl t)]
  | succ d' ih =>
    have hlt : t < n := by omega
    have hidx : n - 1 - t = d' := by omega
    have hgx : stepVal (wordToBlock n x ⟨t, hlt⟩) =
        if (x / 2 ^ d') % 2 = 1 then 1 else -1 := by
      unfold wordToBlock stepVal; rw [hidx]
      by_cases h : (x / 2 ^ d') % 2 = 1 <;> simp [h]
    have hgy : stepVal (wordToBlock n y ⟨t, hlt⟩) =
        if (y / 2 ^ d') % 2 = 1 then 1 else -1 := by
      unfold wordToBlock stepVal; rw [hidx]
      by_cases h : (y / 2 ^ d') % 2 = 1 <;> simp [h]
    have hg2 : 2 ≤ g := by omega
    have hx1 : prefixIntPos (wordToBlock n x) (t + 1) =
        prefixIntPos (wordToBlock n x) t + (if (x / 2 ^ d') % 2 = 1 then 1 else -1) := by
      rw [prefixIntPos, dite_eq_left hlt, hgx]
    have hy1 : prefixIntPos (wordToBlock n y) (t + 1) =
        prefixIntPos (wordToBlock n y) t + (if (y / 2 ^ d') % 2 = 1 then 1 else -1) := by
      rw [prefixIntPos, dite_eq_left hlt, hgy]
    rw [pairEvalMP, ite_eq_right (by omega), blockOutcomeAux, ite_eq_left hlt]
    simp only [hx1, hy1]
    set bx := (x / 2 ^ d') % 2
    set by_ := (y / 2 ^ d') % 2
    by_cases hbx : bx = 1 <;> by_cases hby : by_ = 1
    · simp only [hbx, hby, ite_true] at hx1 hy1 ⊢
      rw [ite_eq_right (by omega)]
      exact ih (g + 2) (t + 1) (by omega) (by omega) (by omega) (by omega)
    · simp only [hbx, hby, ite_true, ite_false] at hx1 hy1 ⊢
      rw [ite_eq_right (by omega)]
      exact ih g (t + 1) (by omega) hg hev (by omega)
    · simp only [hbx, hby, ite_false, ite_true] at hx1 hy1 ⊢
      rw [ite_eq_right (by omega)]
      exact ih g (t + 1) (by omega) hg hev (by omega)
    · simp only [hbx, hby, ite_false] at hx1 hy1 ⊢
      by_cases heq2 : g = 2
      · rw [ite_eq_left (by omega), heq2, pairEvalMP.eq_def]; simp
      · rw [ite_eq_right (by omega)]
        exact ih (g - 2) (t + 1) (by omega) (by omega) (by omega) (by omega)

end TrieSoundness

section AssembleL27

/-- Full list of all 5,500 length-27 `(word27, weight)` entries (MSB first: `1 ↦ +1, 0 ↦ -1`). -/
def fullEntriesL27 : List (Nat × Nat) :=
  entriesPN.map (fun e => (6 * 2 ^ 24 + e.1, e.2)) ++
  entriesNP.map (fun e => (5 * 2 ^ 24 + e.1, e.2)) ++
  entriesNN.map (fun e => (4 * 2 ^ 24 + e.1, e.2))

private lemma fullEntriesL27_spec :
    ∀ e ∈ fullEntriesL27,
      0 < e.2 ∧ e.1 < 2 ^ 27 ∧
      wordToBlock 27 e.1 ⟨0, by norm_num⟩ = true ∧
      prefixIntPos (wordToBlock 27 e.1) 27 = -1 := by
  have hPN := checkBucket_spec 11 entriesPN upper_checkPN
  have hNP := checkBucket_spec 11 entriesNP upper_checkNP
  have hNN := checkBucket_spec 12 entriesNN upper_checkNN
  intro e he
  unfold fullEntriesL27 at he
  simp only [List.mem_append, List.mem_map] at he
  rcases he with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
  · obtain ⟨hw, hs, hp⟩ := hPN a ha
    refine ⟨hw, by omega, ?_, ?_⟩
    · unfold wordToBlock
      have hdiv : (6 * 2 ^ 24 + a.1) / 2 ^ 26 = 1 := by omega
      change ((6 * 2 ^ 24 + a.1) / 2 ^ 26 % 2 == 1) = true
      rw [hdiv]; rfl
    · rw [prefixIntPos_wordToBlock_end, show (27 : ℕ) = 24 + 3 by norm_num,
        popcountN_add_mul_pow 24 3 6 a.1 hs, hp]
      decide
  · obtain ⟨hw, hs, hp⟩ := hNP a ha
    refine ⟨hw, by omega, ?_, ?_⟩
    · unfold wordToBlock
      have hdiv : (5 * 2 ^ 24 + a.1) / 2 ^ 26 = 1 := by omega
      change ((5 * 2 ^ 24 + a.1) / 2 ^ 26 % 2 == 1) = true
      rw [hdiv]; rfl
    · rw [prefixIntPos_wordToBlock_end, show (27 : ℕ) = 24 + 3 by norm_num,
        popcountN_add_mul_pow 24 3 5 a.1 hs, hp]
      decide
  · obtain ⟨hw, hs, hp⟩ := hNN a ha
    refine ⟨hw, by omega, ?_, ?_⟩
    · unfold wordToBlock
      have hdiv : (4 * 2 ^ 24 + a.1) / 2 ^ 26 = 1 := by omega
      change ((4 * 2 ^ 24 + a.1) / 2 ^ 26 % 2 == 1) = true
      rw [hdiv]; rfl
    · rw [prefixIntPos_wordToBlock_end, show (27 : ℕ) = 24 + 3 by norm_num,
        popcountN_add_mul_pow 24 3 4 a.1 hs, hp]
      decide

private lemma sum_trieMass_mkRoot (tPN tNP tNN : BlockTrie) (ePN eNP eNN : List (Nat × Nat))
    (htPN : tPN = buildTrie 24 ePN) (htNP : tNP = buildTrie 24 eNP) (htNN : tNN = buildTrie 24 eNN)
    (hPN : ∀ e ∈ ePN, e.1 < 2 ^ 24) (hNP : ∀ e ∈ eNP, e.1 < 2 ^ 24) (hNN : ∀ e ∈ eNN, e.1 < 2 ^ 24)
    (f : ℕ → ℕ) :
    let tPos := BlockTrie.node tPN.weight .empty tPN
    let tNeg := BlockTrie.node (Nat.add tNP.weight tNN.weight) tNP tNN
    let tP := BlockTrie.node (Nat.add tPos.weight tNeg.weight) tPos tNeg
    let r := BlockTrie.node tP.weight tP .empty
    ∑ x : Fin (2 ^ 27), trieMass 27 r x.1 * f x.1 =
      ((ePN.map (fun (e : ℕ × ℕ) => (6 * 2 ^ 24 + e.1, e.2)) ++
        eNP.map (fun (e : ℕ × ℕ) => (5 * 2 ^ 24 + e.1, e.2)) ++
        eNN.map (fun (e : ℕ × ℕ) => (4 * 2 ^ 24 + e.1, e.2))).map
          (fun (e : ℕ × ℕ) => e.2 * f e.1)).sum := by
  intro tPos tNeg tP r
  have hsplit3 : ∀ g : ℕ → ℕ,
      (∑ x : Fin (2 ^ 27), g x.1) =
        ∑ p : Fin 8, ∑ s : Fin (2 ^ 24), g (p.1 * 2 ^ 24 + s.1) := by
    intro g
    let e : Fin 8 × Fin (2 ^ 24) ≃ Fin (2 ^ 27) :=
      finProdFinEquiv.trans (finCongr (by norm_num))
    rw [← Fintype.sum_equiv e (fun ps => g (ps.1.1 * 2 ^ 24 + ps.2.1)) (fun x => g x.1)]
    · exact Fintype.sum_prod_type _
    · intro ⟨p, s⟩; simp [e, finProdFinEquiv]; congr 1; ring
  rw [hsplit3 (fun x => trieMass 27 r x * f x)]
  rw [Fin.sum_univ_eight]
  have hm0 : ∀ s : Fin (2 ^ 24), trieMass 27 r s.1 = 0 := fun s => by
    have := s.2; dsimp only [r, tP, tPos, tNeg]; unfold trieMass
    rw [show s.1 / 2 ^ 26 = 0 by omega]; simp [trieMass]
  have hm1 : ∀ s : Fin (2 ^ 24), trieMass 27 r (1 * 2 ^ 24 + s.1) = 0 := fun s => by
    have := s.2; dsimp only [r, tP, tPos, tNeg]; unfold trieMass
    rw [show (1 * 2 ^ 24 + s.1) / 2 ^ 26 = 0 by omega]; simp [trieMass]
  have hm2 : ∀ s : Fin (2 ^ 24), trieMass 27 r (2 * 2 ^ 24 + s.1) = 0 := fun s => by
    have := s.2; dsimp only [r, tP, tPos, tNeg]; unfold trieMass
    rw [show (2 * 2 ^ 24 + s.1) / 2 ^ 26 = 0 by omega]; simp [trieMass]
  have hm3 : ∀ s : Fin (2 ^ 24), trieMass 27 r (3 * 2 ^ 24 + s.1) = 0 := fun s => by
    have := s.2; dsimp only [r, tP, tPos, tNeg]; unfold trieMass
    rw [show (3 * 2 ^ 24 + s.1) / 2 ^ 26 = 0 by omega]; simp [trieMass]
  have hm7 : ∀ s : Fin (2 ^ 24), trieMass 27 r (7 * 2 ^ 24 + s.1) = 0 := fun s => by
    have := s.2; dsimp only [r, tP, tPos, tNeg]
    simp only [trieMass,
      show (7 * 2 ^ 24 + s.1) / 2 ^ 26 = 1 by omega,
      show (7 * 2 ^ 24 + s.1) / 2 ^ 25 = 3 by omega,
      show (7 * 2 ^ 24 + s.1) / 2 ^ 24 = 7 by omega]
    norm_num
  have hm4 : ∀ s : Fin (2 ^ 24),
      trieMass 27 r (4 * 2 ^ 24 + s.1) = trieMass 24 tNN s.1 := fun s => by
    have := s.2; dsimp only [r, tP, tPos, tNeg]
    simp only [trieMass,
      show (4 * 2 ^ 24 + s.1) / 2 ^ 26 = 1 by omega,
      show (4 * 2 ^ 24 + s.1) / 2 ^ 25 = 2 by omega,
      show (4 * 2 ^ 24 + s.1) / 2 ^ 24 = 4 by omega,
      show (1 : ℕ) % 2 = 1 by norm_num,
      show (2 : ℕ) % 2 = 0 by norm_num,
      ite_true, show (0 : ℕ) ≠ 1 by omega, ite_false]
    exact trieMass_add_mul_pow 24 4 s.1 tNN
  have hm5 : ∀ s : Fin (2 ^ 24),
      trieMass 27 r (5 * 2 ^ 24 + s.1) = trieMass 24 tNP s.1 := fun s => by
    have := s.2; dsimp only [r, tP, tPos, tNeg]
    simp only [trieMass,
      show (5 * 2 ^ 24 + s.1) / 2 ^ 26 = 1 by omega,
      show (5 * 2 ^ 24 + s.1) / 2 ^ 25 = 2 by omega,
      show (5 * 2 ^ 24 + s.1) / 2 ^ 24 = 5 by omega,
      show (1 : ℕ) % 2 = 1 by norm_num,
      show (2 : ℕ) % 2 = 0 by norm_num,
      ite_true, show (0 : ℕ) ≠ 1 by omega, ite_false]
    exact trieMass_add_mul_pow 24 5 s.1 tNP
  have hm6 : ∀ s : Fin (2 ^ 24),
      trieMass 27 r (6 * 2 ^ 24 + s.1) = trieMass 24 tPN s.1 := fun s => by
    have := s.2; dsimp only [r, tP, tPos, tNeg]
    simp only [trieMass,
      show (6 * 2 ^ 24 + s.1) / 2 ^ 26 = 1 by omega,
      show (6 * 2 ^ 24 + s.1) / 2 ^ 25 = 3 by omega,
      show (6 * 2 ^ 24 + s.1) / 2 ^ 24 = 6 by omega,
      show (1 : ℕ) % 2 = 1 by norm_num,
      show (6 : ℕ) % 2 = 0 by norm_num,
      ite_true, show (0 : ℕ) ≠ 1 by omega, ite_false]
    exact trieMass_add_mul_pow 24 6 s.1 tPN
  have hfin : (0 : Fin 8).1 = 0 ∧ (1 : Fin 8).1 = 1 ∧ (2 : Fin 8).1 = 2 ∧
      (3 : Fin 8).1 = 3 ∧ (4 : Fin 8).1 = 4 ∧ (5 : Fin 8).1 = 5 ∧
      (6 : Fin 8).1 = 6 ∧ (7 : Fin 8).1 = 7 := by decide
  simp only [hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1,
    hfin.2.2.2.2.2.1, hfin.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2,
    hm0, hm1, hm2, hm3, hm7, hm4, hm5, hm6,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [htNN, htNP, htPN,
      sum_trieMass_buildTrie 24 eNN hNN (fun s => f (4 * 2 ^ 24 + s)),
      sum_trieMass_buildTrie 24 eNP hNP (fun s => f (5 * 2 ^ 24 + s)),
      sum_trieMass_buildTrie 24 ePN hPN (fun s => f (6 * 2 ^ 24 + s))]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  omega

private lemma sum_trieMass_rootTrie (f : ℕ → ℕ) :
    ∑ x : Fin (2 ^ 27), trieMass 27 rootTrie x.1 * f x.1 =
      (fullEntriesL27.map (fun e => e.2 * f e.1)).sum :=
  sum_trieMass_mkRoot triePN trieNP trieNN entriesPN entriesNP entriesNN rfl rfl rfl
    (fun e he => (checkBucket_spec 11 entriesPN upper_checkPN e he).2.1)
    (fun e he => (checkBucket_spec 11 entriesNP upper_checkNP e he).2.1)
    (fun e he => (checkBucket_spec 12 entriesNN upper_checkNN e he).2.1)
    f

private lemma list_sum_map_eq_fin_sum {α : Type*} (l : List α) (g : α → ℕ) :
    (l.map g).sum = ∑ i : Fin l.length, g (l.get i) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      List.get_eq_getElem]
    rw [ih]
    rfl

private lemma evalTriePP_assemble
    (tPN tNP tNN : BlockTrie)
    (hPN : BlockTrie.Wf 24 tPN) (hNP : BlockTrie.Wf 24 tNP) (hNN : BlockTrie.Wf 24 tNN)
    (hwPN : tPN.weight = 233951146082)
    (hwNP : tNP.weight = 184646302710)
    (hwNN : tNN.weight = 581402551214)
    (hwPN_l : tPN.left.weight = 0) (hwPN_r : tPN.right.weight = 233951146082)
    (hwNP_l : tNP.left.weight = 0) (hwNP_r : tNP.right.weight = 184646302710)
    (hwNN_l : tNN.left.weight = 329347379177) (hwNN_r : tNN.right.weight = 252055172037)
    (hwNN_NN_l : tNN.right.left.weight = 239421679210)
    (hwNN_NN_r : tNN.right.right.weight = 12633492827)
    (hPN_PP : evalTriePP 23 2 4 tPN.left tPN.left = (0, 0))
    (hPN_NP : evalTriePP 23 4 4 tPN.right tPN.left = (0, 0))
    (hPN_NN : evalTriePP 23 2 4 tPN.right tPN.right =
      (564666510934001503749262, 80131530169515547432))
    (hNP_PP : evalTriePP 23 2 4 tNP.left tNP.left = (0, 0))
    (hNP_NP : evalTriePP 23 4 4 tNP.right tNP.left = (0, 0))
    (hNP_NN : evalTriePP 23 2 4 tNP.right tNP.right =
      (323040040912374311646009, 40375560947698552635))
    (hNN_PP : evalTriePP 23 2 4 tNN.left tNN.left =
      (914646640497714643135273, 87465240754587582846))
    (hNN_NP : evalTriePP 23 4 4 tNN.right tNN.left = (620045928785026685023385, 0))
    (hNN_NN_PP : evalTriePP 22 2 5 tNN.right.left tNN.right.left =
      (602846124006071508284188, 88689032395221277614))
    (hNN_NN_NP : evalTriePP 22 4 5 tNN.right.right tNN.right.left = (31052165615519001709085, 0))
    (hNN_NN_NN : evalTriePP 22 2 5 tNN.right.right tNN.right.right =
      (2484362277627482356810, 2572365554314912215))
    (hcross_NP_PN : evalTriePP 24 2 3 tNP tPN = (308898512487338233262748, 0))
    (hcross_NN_PN : evalTriePP 24 4 3 tNN tPN = (804807391874488898271370, 0))
    (hcross_NN_NP : evalTriePP 24 4 3 tNN tNP = (679575284555470716954570, 0)) :
    let tPos := BlockTrie.node tPN.weight .empty tPN
    let tNeg := BlockTrie.node (Nat.add tNP.weight tNN.weight) tNP tNN
    let tP := BlockTrie.node (Nat.add tPos.weight tNeg.weight) tPos tNeg
    let r := BlockTrie.node tP.weight tP .empty
    evalTriePP 27 2 0 r r =
      (5879738972617971732241602, 299233729821337872742) := by
  intro tPos tNeg tP r
  have hNN_NN : evalTriePP 23 2 4 tNN.right tNN.right =
      (651506312233857142483433, 91261397949536189829) := by
    rw [evalTriePP_step 22 2 4 (by omega) (by omega) (wf_right hNN) (wf_right hNN),
        evalTriePP_zero, hNN_NN_PP, hNN_NN_NP, hNN_NN_NN, hwNN_NN_l, hwNN_NN_r]
    simp [pairAdd]
  have hPN_full : evalTriePP 24 2 3 tPN tPN =
      (564666510934001503749262, 80131530169515547432) := by
    rw [evalTriePP_step 23 2 3 (by omega) (by omega) hPN hPN,
        evalTriePP_zero, hPN_PP, hPN_NP, hPN_NN, hwPN_l, hwPN_r]
    simp [pairAdd]
  have hNP_full : evalTriePP 24 2 3 tNP tNP =
      (323040040912374311646009, 40375560947698552635) := by
    rw [evalTriePP_step 23 2 3 (by omega) (by omega) hNP hNP,
        evalTriePP_zero, hNP_PP, hNP_NP, hNP_NN, hwNP_l, hwNP_r]
    simp [pairAdd]
  have hNN_full : evalTriePP 24 2 3 tNN tNN =
      (2518253722790173696536287, 178726638704123772675) := by
    rw [evalTriePP_step 23 2 3 (by omega) (by omega) hNN hNN,
        evalTriePP_zero, hNN_PP, hNN_NP, hNN_NN, hwNN_l, hwNN_r]
    simp [pairAdd]
  have htPos : BlockTrie.Wf 25 tPos := wf_node_empty_left hPN
  have htNeg : BlockTrie.Wf 25 tNeg := wf_node_natAdd hNP hNN
  have htP : BlockTrie.Wf 26 tP := wf_node_natAdd htPos htNeg
  have hr : BlockTrie.Wf 27 r := wf_node_empty_right htP
  have h1 : evalTriePP 27 2 0 r r = evalTriePP 26 2 1 tP tP := by
    rw [evalTriePP_step 26 2 0 (by omega) (by omega) hr hr]
    simp [r, BlockTrie.left, BlockTrie.right, evalTriePP_empty_left,
      evalTriePP_empty_right, pairAdd]
  have hPosPos : evalTriePP 25 2 2 tPos tPos = evalTriePP 24 2 3 tPN tPN := by
    rw [evalTriePP_step 24 2 2 (by omega) (by omega) htPos htPos]
    simp [tPos, BlockTrie.left, BlockTrie.right, evalTriePP_empty_left,
      evalTriePP_empty_right, pairAdd]
  have hNegPos : evalTriePP 25 4 2 tNeg tPos =
      pairAdd (evalTriePP 24 2 3 tNP tPN) (evalTriePP 24 4 3 tNN tPN) := by
    rw [evalTriePP_step 24 4 2 (by omega) (by omega) htNeg htPos]
    simp [tNeg, tPos, BlockTrie.left, BlockTrie.right, evalTriePP_empty_right, pairAdd]
  have hNegNeg : evalTriePP 25 2 2 tNeg tNeg =
      pairAdd (pairAdd (pairAdd
        (evalTriePP 24 2 3 tNP tNP)
        (tNP.weight * tNN.weight * 3, 0))
        (evalTriePP 24 4 3 tNN tNP))
        (evalTriePP 24 2 3 tNN tNN) := by
    rw [evalTriePP_step 24 2 2 (by omega) (by omega) htNeg htNeg, evalTriePP_zero]
    simp only [tNeg, BlockTrie.left, BlockTrie.right]
  rw [h1, evalTriePP_step 25 2 1 (by omega) (by omega) htP htP]
  simp only [tP, BlockTrie.left, BlockTrie.right]
  rw [evalTriePP_zero, hPosPos, hNegPos, hNegNeg, hPN_full, hNP_full, hNN_full,
      hcross_NP_PN, hcross_NN_PN, hcross_NN_NP]
  dsimp only [tPos, tNeg]
  simp only [BlockTrie.weight.eq_3, nat_add_eq, hwPN, hwNP, hwNN, pairAdd]

/-- Combine all 8 `decide +kernel` shards to evaluate `evalTriePP 27 2 0 rootTrie rootTrie`. -/
theorem upper_pp_assembled :
    evalTriePP 27 2 0 rootTrie rootTrie =
      (5879738972617971732241602, 299233729821337872742) :=
  evalTriePP_assemble triePN trieNP trieNN
    (wf_buildTrie 24 entriesPN) (wf_buildTrie 24 entriesNP) (wf_buildTrie 24 entriesNN)
    upper_wPN upper_wNP upper_wNN
    upper_wPN_l upper_wPN_r upper_wNP_l upper_wNP_r upper_wNN_l upper_wNN_r
    upper_NN_NN_wl upper_NN_NN_wr
    upper_PN_PP upper_PN_NP upper_PN_NN
    upper_NP_PP upper_NP_NP upper_NP_NN
    upper_NN_PP upper_NN_NP
    upper_NN_NN_PP upper_NN_NN_NP upper_NN_NN_NN
    upper_cross_NP_PN upper_cross_NN_PN upper_cross_NN_NP

/-- Existence of an explicit Borel `MixedStrategy` (`markovMixed`) attaining the exact
`L = 27` ratio `17008469277751418912276166 / 3999401532588357324254660`, together with the
list-level invariants needed to inhabit `DistPreservingBlockCert`. -/
theorem exists_L27_witness_and_specs :
    (fullEntriesL27.map Prod.snd).sum = D_UPPER ∧
    (∀ e ∈ fullEntriesL27,
      0 < e.2 ∧
      wordToBlock 27 e.1 ⟨0, by norm_num⟩ = true ∧
      prefixIntPos (wordToBlock 27 e.1) 27 = -1) ∧
    ∃ x : MixedStrategy,
      symmExpectedTime x ≤ ENNReal.ofReal ((SUM_MU4_UPPER : ℝ) / (DEN_UPPER : ℝ)) := by
  let K := fullEntriesL27.length
  let gens : Fin K → Fin 27 → Bool := fun i => wordToBlock 27 (fullEntriesL27.get i).1
  let w : Fin K → ℕ := fun i => (fullEntriesL27.get i).2
  have hspec : ∀ i : Fin K,
      0 < w i ∧ (fullEntriesL27.get i).1 < 2 ^ 27 ∧
      gens i ⟨0, by norm_num⟩ = true ∧
      prefixIntPos (gens i) 27 = -1 := fun i =>
    fullEntriesL27_spec _ (List.get_mem _ _)
  -- 1. Total weight `∑ i, w i = D_UPPER = 1000000000006`
  have hsum_list : (fullEntriesL27.map Prod.snd).sum = D_UPPER := by
    have h1 := sum_trieMass_rootTrie (fun _ => 1)
    simp only [mul_one] at h1
    rw [← wf_weight_eq_sum wf_rootTrie] at h1
    rw [← h1]
    unfold rootTrie
    dsimp only
    rw [BlockTrie.weight.eq_3, BlockTrie.weight.eq_3, BlockTrie.weight.eq_3, BlockTrie.weight.eq_3,
        nat_add_eq, nat_add_eq, upper_wPN, upper_wNP, upper_wNN]
    norm_num [D_UPPER]
  refine ⟨hsum_list, fun e he => ?_, ?_⟩
  · obtain ⟨h1, _, h3, h4⟩ := fullEntriesL27_spec e he
    exact ⟨h1, h3, h4⟩
  · have hsum_w : ∑ i : Fin K, w i = D_UPPER := by
      rw [← list_sum_map_eq_fin_sum fullEntriesL27 Prod.snd, hsum_list]
    -- 2. Double-sum bridge from `Fin K × Fin K` to `trieMass 27 rootTrie`
    have hdouble : ∀ g : ℕ → ℕ → ℕ,
        (∑ i : Fin K, ∑ j : Fin K, w i * w j * g (fullEntriesL27.get i).1 (fullEntriesL27.get j).1) =
        ∑ x : Fin (2 ^ 27), ∑ y : Fin (2 ^ 27),
          trieMass 27 rootTrie x.1 * trieMass 27 rootTrie y.1 * g x.1 y.1 := by
      intro g
      have hinner : ∀ x : ℕ,
          (∑ y : Fin (2 ^ 27), trieMass 27 rootTrie x * trieMass 27 rootTrie y.1 * g x y.1) =
          trieMass 27 rootTrie x *
            (∑ j : Fin K, w j * g x (fullEntriesL27.get j).1) := by
        intro x
        dsimp only [w]
        rw [← list_sum_map_eq_fin_sum fullEntriesL27 (fun e => e.2 * g x e.1),
            ← sum_trieMass_rootTrie (fun y => g x y), Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hinner]
      rw [sum_trieMass_rootTrie (fun x => ∑ j : Fin K, w j * g x (fullEntriesL27.get j).1),
          list_sum_map_eq_fin_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    -- 3. Sums for `(+1, +1)` and `(-1, -1)`
    have hpp_fst :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * (blockOutcome 27 1 1 (gens i) (gens j)).1 =
          5879738972617971732241602 := by
      have hpt : ∀ x y : ℕ,
          (blockOutcome 27 1 1 (wordToBlock 27 x) (wordToBlock 27 y)).1 =
            (pairEvalPP 27 2 0 x y).1 := fun x y => by
        unfold blockOutcome
        rw [pairEvalPP_eq_blockOutcomeAux 27 27 2 0 x y (by norm_num) (by norm_num) (by norm_num)
          (by simp [prefixIntPos])]
      change ∑ i, ∑ j, w i * w j *
        (blockOutcome 27 1 1 (wordToBlock 27 (fullEntriesL27.get i).1)
          (wordToBlock 27 (fullEntriesL27.get j).1)).1 = _
      simp_rw [hpt]; rw [hdouble (fun x y => (pairEvalPP 27 2 0 x y).1)]
      exact (Prod.mk.inj ((evalTriePP_sound 27 2 0 wf_rootTrie wf_rootTrie).symm.trans
        upper_pp_assembled)).1
    have hpp_snd :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * (blockOutcome 27 1 1 (gens i) (gens j)).2 =
          299233729821337872742 := by
      have hpt : ∀ x y : ℕ,
          (blockOutcome 27 1 1 (wordToBlock 27 x) (wordToBlock 27 y)).2 =
            (pairEvalPP 27 2 0 x y).2 := fun x y => by
        unfold blockOutcome
        rw [pairEvalPP_eq_blockOutcomeAux 27 27 2 0 x y (by norm_num) (by norm_num) (by norm_num)
          (by simp [prefixIntPos])]
      change ∑ i, ∑ j, w i * w j *
        (blockOutcome 27 1 1 (wordToBlock 27 (fullEntriesL27.get i).1)
          (wordToBlock 27 (fullEntriesL27.get j).1)).2 = _
      simp_rw [hpt]; rw [hdouble (fun x y => (pairEvalPP 27 2 0 x y).2)]
      exact (Prod.mk.inj ((evalTriePP_sound 27 2 0 wf_rootTrie wf_rootTrie).symm.trans
        upper_pp_assembled)).2
    have hmm_fst :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * (blockOutcome 27 (-1) (-1) (gens i) (gens j)).1 =
          5879738972617971732241602 := by
      rw [Finset.sum_comm]
      calc _ = ∑ j : Fin K, ∑ i : Fin K, w j * w i * (blockOutcome 27 1 1 (gens j) (gens i)).1 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              rw [mul_comm (w i) (w j), blockOutcome_swap 27 1 1 (gens i) (gens j)]
        _ = _ := hpp_fst
    have hmm_snd :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * (blockOutcome 27 (-1) (-1) (gens i) (gens j)).2 =
          299233729821337872742 := by
      rw [Finset.sum_comm]
      calc _ = ∑ j : Fin K, ∑ i : Fin K, w j * w i * (blockOutcome 27 1 1 (gens j) (gens i)).2 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              rw [mul_comm (w i) (w j), blockOutcome_swap 27 1 1 (gens i) (gens j)]
        _ = _ := hpp_snd
    -- 4. Sums for `(-1, +1)` (including `0` unmet pairs!)
    have hmp_fst :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * (blockOutcome 27 (-1) 1 (gens i) (gens j)).1 =
          4248991332503475447792926 := by
      have hpt : ∀ x y : ℕ,
          (blockOutcome 27 (-1) 1 (wordToBlock 27 x) (wordToBlock 27 y)).1 =
            (pairEvalMP 27 2 0 x y).1 := fun x y => by
        unfold blockOutcome
        rw [pairEvalMP_eq_blockOutcomeAux 27 27 2 0 x y (by norm_num) (by norm_num) (by norm_num)
          (by simp [prefixIntPos])]
      change ∑ i, ∑ j, w i * w j *
        (blockOutcome 27 (-1) 1 (wordToBlock 27 (fullEntriesL27.get i).1)
          (wordToBlock 27 (fullEntriesL27.get j).1)).1 = _
      simp_rw [hpt]; rw [hdouble (fun x y => (pairEvalMP 27 2 0 x y).1)]
      exact (Prod.mk.inj ((evalTrieMP_sound 27 2 0 wf_rootTrie wf_rootTrie).symm.trans
        upper_mp)).1
    have hmp_snd :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * (blockOutcome 27 (-1) 1 (gens i) (gens j)).2 = 0 := by
      have hpt : ∀ x y : ℕ,
          (blockOutcome 27 (-1) 1 (wordToBlock 27 x) (wordToBlock 27 y)).2 =
            (pairEvalMP 27 2 0 x y).2 := fun x y => by
        unfold blockOutcome
        rw [pairEvalMP_eq_blockOutcomeAux 27 27 2 0 x y (by norm_num) (by norm_num) (by norm_num)
          (by simp [prefixIntPos])]
      change ∑ i, ∑ j, w i * w j *
        (blockOutcome 27 (-1) 1 (wordToBlock 27 (fullEntriesL27.get i).1)
          (wordToBlock 27 (fullEntriesL27.get j).1)).2 = _
      simp_rw [hpt]; rw [hdouble (fun x y => (pairEvalMP 27 2 0 x y).2)]
      exact (Prod.mk.inj ((evalTrieMP_sound 27 2 0 wf_rootTrie wf_rootTrie).symm.trans
        upper_mp)).2
    -- 5. Exact outcome for `(+1, -1)`: every pair meets at step `1`!
    have hpm_eq : ∀ i j : Fin K, blockOutcome 27 1 (-1) (gens i) (gens j) = (1, 0) := by
      intro i j
      rw [blockOutcome, blockOutcomeAux, ite_eq_left (by norm_num : (0 : ℕ) < 27)]
      simp only [prefixIntPos, dite_eq_left (by norm_num : (0 : ℕ) < 27),
        (hspec i).2.2.1, (hspec j).2.2.1, stepVal]; norm_num
    have hpm_fst :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * (blockOutcome 27 1 (-1) (gens i) (gens j)).1 =
          D_UPPER ^ 2 := by
      simp_rw [hpm_eq, mul_one]; rw [← Finset.sum_mul_sum, hsum_w, sq]
    have hpm_snd :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * (blockOutcome 27 1 (-1) (gens i) (gens j)).2 = 0 := by
      simp [hpm_eq]
    -- 6. Pairwise distance-preserving property
    have hdp : ∀ i j : Fin K, IsDistancePreserving 27 (gens i) (gens j) := by
      intro i j s₁ s₂ hs₁ hs₂ hunmet
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · rw [(hspec i).2.2.2, (hspec j).2.2.2]
      · rw [hpm_eq i j] at hunmet; simp at hunmet
      · have hzero : w i * w j * (blockOutcome 27 (-1) 1 (gens i) (gens j)).2 = 0 := by
          have h1 := Finset.sum_eq_zero_iff.mp hmp_snd i (Finset.mem_univ i)
          exact Finset.sum_eq_zero_iff.mp h1 j (Finset.mem_univ j)
        rw [hunmet, mul_one] at hzero
        have hpos : 0 < w i * w j := Nat.mul_pos (hspec i).1 (hspec j).1
        omega
      · rw [(hspec i).2.2.2, (hspec j).2.2.2]
    -- 7. Total `blockM4` and `blockP4` sums
    have hM4 :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockM4 27 (gens i) (gens j) = SUM_MU4_UPPER := by
      simp only [blockM4, mul_add, Finset.sum_add_distrib, hpp_fst, hmm_fst, hpm_fst, hmp_fst]
      norm_num [D_UPPER, SUM_MU4_UPPER]
    have hP4 :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockP4 27 (gens i) (gens j) = SUM_Q4_UPPER := by
      simp only [blockP4, mul_add, Finset.sum_add_distrib, hpp_snd, hmm_snd, hpm_snd, hmp_snd]
      norm_num [SUM_Q4_UPPER]
    have hD_pos : 0 < ∑ i : Fin K, w i := by rw [hsum_w]; norm_num [D_UPPER]
    have hP_lt :
        ∑ i : Fin K, ∑ j : Fin K, w i * w j * blockP4 27 (gens i) (gens j) <
          4 * (∑ i : Fin K, w i) ^ 2 := by
      rw [hP4, hsum_w]; norm_num [SUM_Q4_UPPER, D_UPPER]
    refine ⟨markovMixed 27 (by norm_num) gens w hD_pos, ?_⟩
    have hm := symmExpectedTime_markovMixed_le (by norm_num : 0 < 27) gens w hD_pos hdp hP_lt
    rw [hM4, hP4, hsum_w,
      show 4 * D_UPPER ^ 2 - SUM_Q4_UPPER = DEN_UPPER by norm_num [D_UPPER, SUM_Q4_UPPER, DEN_UPPER]] at hm
    exact hm

/-- **Unconditional exact `L = 27` symmetric rendezvous upper bound**:
`symmetricRendezvousValue ≤ 17008469277751418912276166 / 3999401532588357324254660`
(`≈ 4.252753603048 < 4.252754 < 4.25276`). -/
theorem symmetricRendezvousValue_le_L27_exact :
    symmetricRendezvousValue ≤
      ENNReal.ofReal ((SUM_MU4_UPPER : ℝ) / (DEN_UPPER : ℝ)) := by
  obtain ⟨_, _, x, hx⟩ := exists_L27_witness_and_specs
  exact le_trans (iInf_le _ x) hx

/-- **Tight decimal upper bound**: `symmetricRendezvousValue ≤ 4.252754`. -/
theorem symmetricRendezvousValue_le_4252754 :
    symmetricRendezvousValue ≤ ENNReal.ofReal (4252754 / 1000000 : ℝ) :=
  le_trans symmetricRendezvousValue_le_L27_exact
    (ENNReal.ofReal_le_ofReal (by norm_num [SUM_MU4_UPPER, DEN_UPPER]))

/-- **Headline decimal upper bound**: `symmetricRendezvousValue ≤ 4.25276`. -/
theorem symmetricRendezvousValue_le_425276 :
    symmetricRendezvousValue ≤ ENNReal.ofReal (425276 / 100000 : ℝ) :=
  le_trans symmetricRendezvousValue_le_L27_exact
    (ENNReal.ofReal_le_ofReal (by norm_num [SUM_MU4_UPPER, DEN_UPPER]))

end AssembleL27

end MathCS.SymmetricRendezvous
