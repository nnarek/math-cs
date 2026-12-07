import MathCS.OEIS.A085794.PaperII
import MathCS.OEIS.A085794.Certificate

namespace A085794

/-! #### 15A. Bit-Packed Word Encoding & Soundness of `A085794Cert` Evaluators -/

private theorem nat_add (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_div (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nat_mod (a b : Nat) : Nat.mod a b = a % b := rfl

private theorem nat_beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private theorem nat_ble_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem cond_true_eq_true {b1 b2 : Bool} (h : cond b1 b2 false = true) :
    b1 = true ∧ b2 = true := by
  cases b1 with
  | false => simp at h
  | true => exact ⟨rfl, h⟩

private theorem cond_false_eq_true {b1 b2 : Bool} (h : cond b1 false b2 = true) :
    b1 = false ∧ b2 = true := by
  cases b1 with
  | true => simp at h
  | false => exact ⟨rfl, h⟩

private theorem cond_option_some {α : Type} {b : Bool} {x : Option α} {v : α}
    (h : cond b x none = some v) : b = true ∧ x = some v := by
  cases b with
  | false => simp at h
  | true => exact ⟨rfl, h⟩

private theorem cond_option_none_some {α : Type} {b : Bool} {x : Option α} {v : α}
    (h : cond b none x = some v) : b = false ∧ x = some v := by
  cases b with
  | true => simp at h
  | false => exact ⟨rfl, h⟩

def packWord (w : List (Fin 3)) : Nat :=
  w.foldl (fun acc c => Nat.add (Nat.mul acc 4) c.val) 0

theorem packWord_nil : packWord [] = 0 := rfl

theorem packWord_append_singleton (w : List (Fin 3)) (c : Fin 3) :
    packWord (w ++ [c]) = Nat.add (Nat.mul (packWord w) 4) c.val := by
  simp [packWord, List.foldl_append]

private theorem foldl_pack_shift (u : List (Fin 3)) :
    ∀ (a : Nat), u.foldl (fun acc c => Nat.add (Nat.mul acc 4) c.val) a =
      a * 4 ^ u.length + packWord u := by
  induction u with
  | nil => intro a; simp [packWord]
  | cons x xs ih =>
    intro a
    simp only [packWord, List.foldl_cons, List.length_cons]
    rw [ih (Nat.add (Nat.mul a 4) x.val), ih (Nat.add (Nat.mul 0 4) x.val)]
    have hpow : 4 ^ (xs.length + 1) = 4 * 4 ^ xs.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    simp only [nat_mul, nat_add, Nat.zero_mul, Nat.zero_add]
    have h1 : (a * 4 + x.val) * 4 ^ xs.length = a * (4 * 4 ^ xs.length) + x.val * 4 ^ xs.length := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega

theorem packWord_append (u v : List (Fin 3)) :
    packWord (u ++ v) = packWord u * 4 ^ v.length + packWord v := by
  unfold packWord
  rw [List.foldl_append]
  exact foldl_pack_shift v _

theorem packWord_cons (a : Fin 3) (xs : List (Fin 3)) :
    packWord (a :: xs) = a.val * 4 ^ xs.length + packWord xs := by
  have h := packWord_append [a] xs
  simpa [packWord, nat_mul, nat_add] using h

theorem packWord_lt (w : List (Fin 3)) : packWord w < 4 ^ w.length := by
  induction w with
  | nil => simp [packWord]
  | cons a xs ih =>
    rw [packWord_cons, List.length_cons, Nat.pow_succ]
    have ha : a.val ≤ 2 := by have := a.isLt; omega
    have hmul : a.val * 4 ^ xs.length ≤ 2 * 4 ^ xs.length := Nat.mul_le_mul_right _ ha
    omega

theorem packWord_append_div (u v : List (Fin 3)) :
    packWord (u ++ v) / 4 ^ v.length = packWord u := by
  rw [packWord_append, Nat.mul_comm (packWord u),
      Nat.mul_add_div (Nat.pow_pos (by omega : 0 < 4)),
      Nat.div_eq_of_lt (packWord_lt v), Nat.add_zero]

theorem packWord_append_mod (u v : List (Fin 3)) :
    packWord (u ++ v) % 4 ^ v.length = packWord v := by
  rw [packWord_append, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (packWord_lt v)]

theorem packWord_inj : ∀ {u v : List (Fin 3)}, u.length = v.length → packWord u = packWord v → u = v
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | a :: xs, b :: ys, hlen, heq => by
    simp only [List.length_cons] at hlen
    have hxs : xs.length = ys.length := by omega
    rw [packWord_cons, packWord_cons, hxs] at heq
    have hltX : packWord xs < 4 ^ ys.length := hxs ▸ packWord_lt xs
    have hltY : packWord ys < 4 ^ ys.length := packWord_lt ys
    have hpos : 0 < 4 ^ ys.length := Nat.pow_pos (by omega)
    have hdiv : a.val = b.val := by
      have h1 : (a.val * 4 ^ ys.length + packWord xs) / 4 ^ ys.length = a.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hltX, Nat.add_zero]
      have h2 : (b.val * 4 ^ ys.length + packWord ys) / 4 ^ ys.length = b.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hltY, Nat.add_zero]
      rw [← h1, heq, h2]
    have hmod : packWord xs = packWord ys := by
      have h1 : (a.val * 4 ^ ys.length + packWord xs) % 4 ^ ys.length = packWord xs := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hltX]
      have h2 : (b.val * 4 ^ ys.length + packWord ys) % 4 ^ ys.length = packWord ys := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hltY]
      rw [← h1, heq, h2]
    rw [Fin.ext hdiv, packWord_inj hxs hmod]

theorem packWord_take (w : List (Fin 3)) {pos : Nat} (_hpos : pos ≤ w.length) :
    packWord (w.take pos) = packWord w / 4 ^ (w.length - pos) := by
  have hsp : w.take pos ++ w.drop pos = w := List.take_append_drop pos w
  have hdlen : (w.drop pos).length = w.length - pos := List.length_drop
  have h := packWord_append_div (w.take pos) (w.drop pos)
  rw [hsp, hdlen] at h
  exact h.symm

theorem packWord_getElem (w : List (Fin 3)) {pos : Nat} (hpos : pos < w.length) :
    (packWord w / 4 ^ (w.length - 1 - pos)) % 4 = (w[pos]'hpos).val := by
  have h1 : w.take (pos + 1) = w.take pos ++ [w[pos]'hpos] := List.take_succ_eq_append_getElem hpos
  have h2 := packWord_take w (by omega : pos + 1 ≤ w.length)
  rw [h1, packWord_append_singleton] at h2
  have he : w.length - (pos + 1) = w.length - 1 - pos := by omega
  rw [he] at h2
  rw [← h2]
  simp only [nat_add, nat_mul]
  have hlt : (w[pos]'hpos).val < 4 := by have := (w[pos]'hpos).isLt; omega
  omega

theorem packWord_last (w : List (Fin 3)) (hw : w.length ≥ 1) :
    packWord w % 4 = (w[w.length - 1]'(by omega)).val := by
  have h := packWord_getElem w (pos := w.length - 1) (by omega)
  have he : w.length - 1 - (w.length - 1) = 0 := by omega
  rw [he] at h
  simpa using h

theorem packWord_x2 (w : List (Fin 3)) (hw : w.length ≥ 1) :
    packWord (w ++ w.take (w.length - 1)) =
      Nat.add (Nat.mul (packWord w) (4 ^ (w.length - 1))) (Nat.div (packWord w) 4) := by
  rw [packWord_append]
  have htlen : (w.take (w.length - 1)).length = w.length - 1 := by
    rw [List.length_take]; omega
  rw [htlen, packWord_take w (by omega : w.length - 1 ≤ w.length)]
  have he : w.length - (w.length - 1) = 1 := by omega
  rw [he, Nat.pow_one]
  rfl

theorem pow4_eq (n : Nat) : A085794Cert.pow4 n = 4 ^ n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
  | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39
  | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49
  | 50 => rfl
  | n + 51 => rfl

theorem finSquareFree_prefix {u v : List (Fin 3)} (hsf : FinSquareFree (u ++ v)) :
    FinSquareFree u := by
  intro i p hp hle
  rcases hsf i p hp (by simp; omega) with ⟨k, hk, hne⟩
  refine ⟨k, hk, ?_⟩
  rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hne
  exact hne

theorem finSquareFree_drop {u : List (Fin 3)} (k : Nat) (hsf : FinSquareFree u) :
    FinSquareFree (u.drop k) := by
  intro i p hp hle
  simp only [List.length_drop] at hle
  rcases hsf (k + i) p hp (by omega) with ⟨t, ht, hne⟩
  refine ⟨t, ht, ?_⟩
  simp only [List.getElem_drop]
  have h1 : u[k + (i + t)]'(by omega) = u[k + i + t]'(by omega) := by congr 1; omega
  have h2 : u[k + (i + p + t)]'(by omega) = u[k + i + p + t]'(by omega) := by congr 1; omega
  rw [h1, h2]
  exact hne

theorem cert_extendableBy_of_sf_append : ∀ (ext u : List (Fin 3)),
    FinSquareFree (u ++ ext) → ExtendableBy u ext.length
  | [], u, hsf => by simpa [ExtendableBy] using hsf
  | c :: rest, u, hsf => by
    have hih : ExtendableBy (u ++ [c]) rest.length :=
      cert_extendableBy_of_sf_append rest (u ++ [c]) (by simpa [List.append_assoc] using hsf)
    simp only [List.length_cons, ExtendableBy]
    match c with
    | ⟨0, _⟩ => left; exact hih
    | ⟨1, _⟩ => right; left; exact hih
    | ⟨2, _⟩ => right; right; exact hih

/-- Core equivalence: `Nat.beq (bits % 4^p) ((bits / 4^p) % 4^p) = true` iff the last `2*p` letters form a square `b ++ b`. -/
theorem suffix_sq_iff (w : List (Fin 3)) {p : Nat} (h2p : 2 * p ≤ w.length) :
    Nat.beq (Nat.mod (packWord w) (4 ^ p)) (Nat.mod (Nat.div (packWord w) (4 ^ p)) (4 ^ p)) = true ↔
      ∀ k (hk : k < p), w[w.length - 2 * p + k]'(by omega) = w[w.length - p + k]'(by omega) := by
  let a := w.take (w.length - 2 * p)
  let b := (w.drop (w.length - 2 * p)).take p
  let c := w.drop (w.length - p)
  have halen : a.length = w.length - 2 * p := by simp [a]
  have hblen : b.length = p := by simp [b]; omega
  have hclen : c.length = p := by
    have : c = w.drop (w.length - p) := rfl
    rw [this, List.length_drop]; omega
  have hab : a ++ b = w.take (w.length - p) := by
    apply List.ext_getElem
    · simp [halen, hblen]; omega
    · intro i h1 h2
      by_cases hi : i < a.length
      · rw [List.getElem_append_left hi]
        simp [a]
      · rw [List.getElem_append_right (by omega)]
        simp only [b, List.getElem_take, List.getElem_drop, halen]
        congr 1; omega
  have habc : (a ++ b) ++ c = w := by
    rw [hab]; exact List.take_append_drop (w.length - p) w
  have hmod1 : Nat.mod (packWord w) (4 ^ p) = packWord c := by
    have h := packWord_append_mod (a ++ b) c
    rw [habc, hclen] at h
    exact h
  have hdiv1 : Nat.div (packWord w) (4 ^ p) = packWord (a ++ b) := by
    have h := packWord_append_div (a ++ b) c
    rw [habc, hclen] at h
    exact h
  have hmod2 : Nat.mod (packWord (a ++ b)) (4 ^ p) = packWord b := by
    have h := packWord_append_mod a b
    rw [hblen] at h
    exact h
  rw [hmod1, hdiv1, hmod2, nat_beq_iff]
  constructor
  · intro heq k hk
    have hcb : c = b := packWord_inj (by omega) heq
    have h1 : b[k]'(by omega) = w[w.length - 2 * p + k]'(by omega) := by simp [b]
    have h2 : c[k]'(by omega) = w[w.length - p + k]'(by omega) := by simp [c]
    rw [← h1, ← h2]
    exact congrArg (fun l : List (Fin 3) => l[k]?) hcb |> fun h => by
      simp [List.getElem?_eq_getElem (by omega : k < c.length),
            List.getElem?_eq_getElem (by omega : k < b.length)] at h
      exact h.symm
  · intro hall
    have hcb : c = b := by
      apply List.ext_getElem (by omega)
      intro k hk1 hk2
      have hk : k < p := by omega
      have h1 : b[k]'hk2 = w[w.length - 2 * p + k]'(by omega) := by simp [b]
      have h2 : c[k]'hk1 = w[w.length - p + k]'(by omega) := by simp [c]
      rw [h1, h2, hall k hk]
    rw [hcb]

theorem cert_hasSq_sound {w : List (Fin 3)} {p : Nat}
    (h : A085794Cert.hasSq (packWord w) w.length p = true) :
    ¬ FinSquareFree w := by
  unfold A085794Cert.hasSq at h
  rcases cond_true_eq_true h with ⟨h1, h⟩
  rcases cond_true_eq_true h with ⟨h2, h⟩
  dsimp only at h
  rw [pow4_eq] at h
  have hp1 : 1 ≤ p := Nat.le_of_ble_eq_true h1
  have h2p : 2 * p ≤ w.length := Nat.le_of_ble_eq_true h2
  have hall := (suffix_sq_iff w h2p).mp h
  intro hsf
  rcases hsf (w.length - 2 * p) p (by omega) (by omega) with ⟨k, hk, hne⟩
  apply hne
  have he : w.length - 2 * p + p + k = w.length - p + k := by omega
  have := hall k hk
  simpa [he] using this

private theorem cert_noSqLoop_sound (w : List (Fin 3)) :
    ∀ (k p0 : Nat), A085794Cert.noSqLoop (packWord w) k (4 ^ p0) = true →
      ∀ p, p0 ≤ p → p < p0 + k → ∀ (h2p : 2 * p ≤ w.length),
        ∃ k', ∃ (_hk' : k' < p),
          w[w.length - 2 * p + k']'(by omega) ≠ w[w.length - p + k']'(by omega)
  | 0, _, _, _, hp1, hp2, _ => by omega
  | k + 1, p0, h, p, hp1, hp2, h2p => by
    unfold A085794Cert.noSqLoop at h
    rcases cond_false_eq_true h with ⟨hsq, hnext⟩
    by_cases hpeq : p = p0
    · subst hpeq
      refine Classical.byContradiction fun hno => ?_
      have hall : ∀ k' (hk' : k' < p), w[w.length - 2 * p + k']'(by omega) = w[w.length - p + k']'(by omega) := by
        intro k' hk'
        exact Classical.byContradiction fun hne => hno ⟨k', hk', hne⟩
      have ht := (suffix_sq_iff w h2p).mpr hall
      rw [ht] at hsq; cases hsq
    · have hmul : Nat.mul (4 ^ p0) 4 = 4 ^ (p0 + 1) := by rw [Nat.pow_succ]; rfl
      rw [hmul] at hnext
      exact cert_noSqLoop_sound w k (p0 + 1) hnext p (by omega) (by omega) h2p

private theorem noSq_single {w : List (Fin 3)} {p : Nat} (h2p : 2 * p ≤ w.length)
    (h : Nat.beq (Nat.mod (packWord w) (4 ^ p)) (Nat.mod (Nat.div (packWord w) (4 ^ p)) (4 ^ p)) = false) :
    ∃ k', ∃ (_hk' : k' < p),
      w[w.length - 2 * p + k']'(by omega) ≠ w[w.length - p + k']'(by omega) := by
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ k' (hk' : k' < p), w[w.length - 2 * p + k']'(by omega) = w[w.length - p + k']'(by omega) := by
    intro k' hk'
    exact Classical.byContradiction fun hne => hno ⟨k', hk', hne⟩
  have ht := (suffix_sq_iff w h2p).mpr hall
  rw [ht] at h; cases h

private theorem noSq8_elim (w : List (Fin 3)) (s : Nat)
    (h0 : Nat.beq (Nat.mod (packWord w) (4 ^ s)) (Nat.mod (Nat.div (packWord w) (4 ^ s)) (4 ^ s)) = false)
    (h1 : Nat.beq (Nat.mod (packWord w) (4 ^ (s + 1))) (Nat.mod (Nat.div (packWord w) (4 ^ (s + 1))) (4 ^ (s + 1))) = false)
    (h2 : Nat.beq (Nat.mod (packWord w) (4 ^ (s + 2))) (Nat.mod (Nat.div (packWord w) (4 ^ (s + 2))) (4 ^ (s + 2))) = false)
    (h3 : Nat.beq (Nat.mod (packWord w) (4 ^ (s + 3))) (Nat.mod (Nat.div (packWord w) (4 ^ (s + 3))) (4 ^ (s + 3))) = false)
    (h4 : Nat.beq (Nat.mod (packWord w) (4 ^ (s + 4))) (Nat.mod (Nat.div (packWord w) (4 ^ (s + 4))) (4 ^ (s + 4))) = false)
    (h5 : Nat.beq (Nat.mod (packWord w) (4 ^ (s + 5))) (Nat.mod (Nat.div (packWord w) (4 ^ (s + 5))) (4 ^ (s + 5))) = false)
    (h6 : Nat.beq (Nat.mod (packWord w) (4 ^ (s + 6))) (Nat.mod (Nat.div (packWord w) (4 ^ (s + 6))) (4 ^ (s + 6))) = false)
    (h7 : Nat.beq (Nat.mod (packWord w) (4 ^ (s + 7))) (Nat.mod (Nat.div (packWord w) (4 ^ (s + 7))) (4 ^ (s + 7))) = false)
    {p : Nat} (hp1 : s ≤ p) (hp2 : p < s + 8) (h2p : 2 * p ≤ w.length) :
    ∃ k', ∃ (_hk' : k' < p),
      w[w.length - 2 * p + k']'(by omega) ≠ w[w.length - p + k']'(by omega) := by
  have hcase : p = s ∨ p = s + 1 ∨ p = s + 2 ∨ p = s + 3 ∨
               p = s + 4 ∨ p = s + 5 ∨ p = s + 6 ∨ p = s + 7 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noSq_single h2p h0
  · exact noSq_single h2p h1
  · exact noSq_single h2p h2
  · exact noSq_single h2p h3
  · exact noSq_single h2p h4
  · exact noSq_single h2p h5
  · exact noSq_single h2p h6
  · exact noSq_single h2p h7

private theorem noSq8a_sound {w : List (Fin 3)} (h : A085794Cert.noSq8a (packWord w) = true)
    {p : Nat} (hp1 : 1 ≤ p) (hp2 : p < 9) (h2p : 2 * p ≤ w.length) :
    ∃ k', ∃ (_hk' : k' < p),
      w[w.length - 2 * p + k']'(by omega) ≠ w[w.length - p + k']'(by omega) := by
  unfold A085794Cert.noSq8a at h
  rcases cond_false_eq_true h with ⟨h0, h⟩
  rcases cond_false_eq_true h with ⟨h1, h⟩
  rcases cond_false_eq_true h with ⟨h2, h⟩
  rcases cond_false_eq_true h with ⟨h3, h⟩
  rcases cond_false_eq_true h with ⟨h4, h⟩
  rcases cond_false_eq_true h with ⟨h5, h⟩
  rcases cond_false_eq_true h with ⟨h6, h⟩
  rcases cond_false_eq_true h with ⟨h7, _⟩
  exact noSq8_elim w 1 h0 h1 h2 h3 h4 h5 h6 h7 hp1 hp2 h2p

private theorem noSq8b_sound {w : List (Fin 3)} (h : A085794Cert.noSq8b (packWord w) = true)
    {p : Nat} (hp1 : 9 ≤ p) (hp2 : p < 17) (h2p : 2 * p ≤ w.length) :
    ∃ k', ∃ (_hk' : k' < p),
      w[w.length - 2 * p + k']'(by omega) ≠ w[w.length - p + k']'(by omega) := by
  unfold A085794Cert.noSq8b at h
  rcases cond_false_eq_true h with ⟨h0, h⟩
  rcases cond_false_eq_true h with ⟨h1, h⟩
  rcases cond_false_eq_true h with ⟨h2, h⟩
  rcases cond_false_eq_true h with ⟨h3, h⟩
  rcases cond_false_eq_true h with ⟨h4, h⟩
  rcases cond_false_eq_true h with ⟨h5, h⟩
  rcases cond_false_eq_true h with ⟨h6, h⟩
  rcases cond_false_eq_true h with ⟨h7, _⟩
  exact noSq8_elim w 9 h0 h1 h2 h3 h4 h5 h6 h7 hp1 hp2 h2p

private theorem noSq8c_sound {w : List (Fin 3)} (h : A085794Cert.noSq8c (packWord w) = true)
    {p : Nat} (hp1 : 17 ≤ p) (hp2 : p < 25) (h2p : 2 * p ≤ w.length) :
    ∃ k', ∃ (_hk' : k' < p),
      w[w.length - 2 * p + k']'(by omega) ≠ w[w.length - p + k']'(by omega) := by
  unfold A085794Cert.noSq8c at h
  rcases cond_false_eq_true h with ⟨h0, h⟩
  rcases cond_false_eq_true h with ⟨h1, h⟩
  rcases cond_false_eq_true h with ⟨h2, h⟩
  rcases cond_false_eq_true h with ⟨h3, h⟩
  rcases cond_false_eq_true h with ⟨h4, h⟩
  rcases cond_false_eq_true h with ⟨h5, h⟩
  rcases cond_false_eq_true h with ⟨h6, h⟩
  rcases cond_false_eq_true h with ⟨h7, _⟩
  exact noSq8_elim w 17 h0 h1 h2 h3 h4 h5 h6 h7 hp1 hp2 h2p

private theorem noSq8d_sound {w : List (Fin 3)} (h : A085794Cert.noSq8d (packWord w) = true)
    {p : Nat} (hp1 : 25 ≤ p) (hp2 : p < 33) (h2p : 2 * p ≤ w.length) :
    ∃ k', ∃ (_hk' : k' < p),
      w[w.length - 2 * p + k']'(by omega) ≠ w[w.length - p + k']'(by omega) := by
  unfold A085794Cert.noSq8d at h
  rcases cond_false_eq_true h with ⟨h0, h⟩
  rcases cond_false_eq_true h with ⟨h1, h⟩
  rcases cond_false_eq_true h with ⟨h2, h⟩
  rcases cond_false_eq_true h with ⟨h3, h⟩
  rcases cond_false_eq_true h with ⟨h4, h⟩
  rcases cond_false_eq_true h with ⟨h5, h⟩
  rcases cond_false_eq_true h with ⟨h6, h⟩
  rcases cond_false_eq_true h with ⟨h7, _⟩
  exact noSq8_elim w 25 h0 h1 h2 h3 h4 h5 h6 h7 hp1 hp2 h2p

private theorem noSq8e_sound {w : List (Fin 3)} (h : A085794Cert.noSq8e (packWord w) = true)
    {p : Nat} (hp1 : 33 ≤ p) (hp2 : p < 41) (h2p : 2 * p ≤ w.length) :
    ∃ k', ∃ (_hk' : k' < p),
      w[w.length - 2 * p + k']'(by omega) ≠ w[w.length - p + k']'(by omega) := by
  unfold A085794Cert.noSq8e at h
  rcases cond_false_eq_true h with ⟨h0, h⟩
  rcases cond_false_eq_true h with ⟨h1, h⟩
  rcases cond_false_eq_true h with ⟨h2, h⟩
  rcases cond_false_eq_true h with ⟨h3, h⟩
  rcases cond_false_eq_true h with ⟨h4, h⟩
  rcases cond_false_eq_true h with ⟨h5, h⟩
  rcases cond_false_eq_true h with ⟨h6, h⟩
  rcases cond_false_eq_true h with ⟨h7, _⟩
  exact noSq8_elim w 33 h0 h1 h2 h3 h4 h5 h6 h7 hp1 hp2 h2p

theorem cert_noSqFast_sound {w : List (Fin 3)}
    (h : A085794Cert.noSqFast (packWord w) w.length = true)
    {p : Nat} (hp1 : 1 ≤ p) (h2p : 2 * p ≤ w.length) :
    ∃ k', ∃ (_hk' : k' < p),
      w[w.length - 2 * p + k']'(by omega) ≠ w[w.length - p + k']'(by omega) := by
  unfold A085794Cert.noSqFast at h
  dsimp only at h
  have hpLe : p ≤ Nat.div w.length 2 := by rw [nat_div]; omega
  cases hb8 : Nat.ble (Nat.div w.length 2) 8 with
  | true =>
    simp only [hb8, Bool.cond_true] at h
    exact cert_noSqLoop_sound w (Nat.div w.length 2) 1 h p hp1 (by omega) h2p
  | false =>
    simp only [hb8, Bool.cond_false] at h
    rcases cond_true_eq_true h with ⟨ha, h⟩
    by_cases hp9 : p < 9
    · exact noSq8a_sound ha hp1 hp9 h2p
    cases hb16 : Nat.ble (Nat.div w.length 2) 16 with
    | true =>
      simp only [hb16, Bool.cond_true] at h
      exact cert_noSqLoop_sound w (Nat.sub (Nat.div w.length 2) 8) 9 h p (by omega) (by rw [nat_sub]; omega) h2p
    | false =>
      simp only [hb16, Bool.cond_false] at h
      rcases cond_true_eq_true h with ⟨hb, h⟩
      by_cases hp17 : p < 17
      · exact noSq8b_sound hb (by omega) hp17 h2p
      cases hb24 : Nat.ble (Nat.div w.length 2) 24 with
      | true =>
        simp only [hb24, Bool.cond_true] at h
        exact cert_noSqLoop_sound w (Nat.sub (Nat.div w.length 2) 16) 17 h p (by omega) (by rw [nat_sub]; omega) h2p
      | false =>
        simp only [hb24, Bool.cond_false] at h
        rcases cond_true_eq_true h with ⟨hc, h⟩
        by_cases hp25 : p < 25
        · exact noSq8c_sound hc (by omega) hp25 h2p
        cases hb32 : Nat.ble (Nat.div w.length 2) 32 with
        | true =>
          simp only [hb32, Bool.cond_true] at h
          exact cert_noSqLoop_sound w (Nat.sub (Nat.div w.length 2) 24) 25 h p (by omega) (by rw [nat_sub]; omega) h2p
        | false =>
          simp only [hb32, Bool.cond_false] at h
          rcases cond_true_eq_true h with ⟨hd, h⟩
          by_cases hp33 : p < 33
          · exact noSq8d_sound hd (by omega) hp33 h2p
          cases hb40 : Nat.ble (Nat.div w.length 2) 40 with
          | true =>
            simp only [hb40, Bool.cond_true] at h
            exact cert_noSqLoop_sound w (Nat.sub (Nat.div w.length 2) 32) 33 h p (by omega) (by rw [nat_sub]; omega) h2p
          | false =>
            simp only [hb40, Bool.cond_false] at h
            rcases cond_true_eq_true h with ⟨he, h⟩
            by_cases hp41 : p < 41
            · exact noSq8e_sound he (by omega) hp41 h2p
            exact cert_noSqLoop_sound w (Nat.sub (Nat.div w.length 2) 40) 41 h p (by omega) (by rw [nat_sub]; omega) h2p

theorem cert_noSqFast_step {u : List (Fin 3)} {c : Fin 3}
    (hsf : FinSquareFree u)
    (hno : A085794Cert.noSqFast (Nat.add (Nat.mul (packWord u) 4) c.val) (Nat.add u.length 1) = true) :
    FinSquareFree (u ++ [c]) := by
  have hno' : A085794Cert.noSqFast (packWord (u ++ [c])) (u ++ [c]).length = true := by
    simpa [packWord_append_singleton, List.length_append, List.length_singleton] using hno
  intro i p hp hle
  simp only [List.length_append, List.length_singleton] at hle
  by_cases hlt : i + 2 * p ≤ u.length
  · rcases hsf i p hp hlt with ⟨k, hk, hne⟩
    refine ⟨k, hk, ?_⟩
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact hne
  · have h2p : 2 * p ≤ (u ++ [c]).length := by simp; omega
    rcases cert_noSqFast_sound hno' (by omega) h2p with ⟨k, hk, hne⟩
    refine ⟨k, hk, ?_⟩
    have h1 : (u ++ [c])[i + k]'(by simp; omega) = (u ++ [c])[(u ++ [c]).length - 2 * p + k]'(by simp; omega) := by
      congr 1; simp; omega
    have h2 : (u ++ [c])[i + p + k]'(by simp; omega) = (u ++ [c])[(u ++ [c]).length - p + k]'(by simp; omega) := by
      congr 1; simp; omega
    rw [h1, h2]
    exact hne

private def c1Of (h : Nat) : Nat := match h with | 0 => 1 | _ => 0
private def c2Of (h : Nat) : Nat := match h with | 2 => 1 | _ => 2

private theorem not_finSquareFree_repeat_last {u : List (Fin 3)} (hu : u.length ≥ 1)
    {c : Fin 3} (hc : c.val = packWord u % 4) : ¬ FinSquareFree (u ++ [c]) := by
  intro hsf
  rcases hsf (u.length - 1) 1 (by omega) (by simp; omega) with ⟨k, hk, hne⟩
  have hk0 : k = 0 := by omega
  subst hk0
  apply hne
  have hlast := packWord_last u hu
  rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
  have e : u.length - 1 + 1 + 0 - u.length = 0 := by omega
  simp only [e, List.getElem_cons_zero, Nat.add_zero]
  exact Fin.ext (by omega)

private theorem fin3_cases_from_head {h : Nat} (hh : h < 3) (c : Fin 3) :
    c.val = h ∨ c.val = c1Of h ∨ c.val = c2Of h := by
  have hc := c.isLt
  have : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases this with rfl | rfl | rfl
  · change c.val = 0 ∨ c.val = 1 ∨ c.val = 2; omega
  · change c.val = 1 ∨ c.val = 0 ∨ c.val = 2; omega
  · change c.val = 2 ∨ c.val = 0 ∨ c.val = 1; omega

theorem cert_checkNotExt_sound :
    ∀ (d : Nat) (cert : A085794Cert.NotExtCert) (u : List (Fin 3)),
      u.length ≥ 1 →
      A085794Cert.checkNotExt (packWord u) u.length d cert = true →
      ¬ ExtendableBy u d
  | d, .dead p, u, _, h, hext => by
    cases d with
    | zero => exact cert_hasSq_sound h (extendableBy_zero_of 0 u hext)
    | succ d' => exact cert_hasSq_sound h (extendableBy_zero_of (d' + 1) u hext)
  | 0, .br _ _, _, _, h, _ => by simp [A085794Cert.checkNotExt] at h
  | d + 1, .br t1 t2, u, hu, h, hext => by
    unfold A085794Cert.checkNotExt at h
    dsimp only at h
    rcases cond_true_eq_true h with ⟨ht1, ht2⟩
    have hmod_lt : Nat.mod (packWord u) 4 < 3 := by
      rw [nat_mod, packWord_last u hu]
      exact (u[u.length - 1]'(by omega)).isLt
    have hstep : ∀ c : Fin 3, ¬ ExtendableBy (u ++ [c]) d := by
      intro c hc
      rcases fin3_cases_from_head hmod_lt c with hEq | hC1 | hC2
      · exact not_finSquareFree_repeat_last hu hEq (extendableBy_zero_of d _ hc)
      · have hp : packWord (u ++ [c]) = Nat.add (Nat.mul (packWord u) 4) (c1Of (Nat.mod (packWord u) 4)) := by
          rw [packWord_append_singleton, hC1]
        have hl : (u ++ [c]).length = Nat.add u.length 1 := by simp only [List.length_append, List.length_singleton]
        have ht1' : A085794Cert.checkNotExt (packWord (u ++ [c])) (u ++ [c]).length d t1 = true := by
          rw [hp, hl]; exact ht1
        exact cert_checkNotExt_sound d t1 (u ++ [c]) (by simp) ht1' hc
      · have hp : packWord (u ++ [c]) = Nat.add (Nat.mul (packWord u) 4) (c2Of (Nat.mod (packWord u) 4)) := by
          rw [packWord_append_singleton, hC2]
        have hl : (u ++ [c]).length = Nat.add u.length 1 := by simp only [List.length_append, List.length_singleton]
        have ht2' : A085794Cert.checkNotExt (packWord (u ++ [c])) (u ++ [c]).length d t2 = true := by
          rw [hp, hl]; exact ht2
        exact cert_checkNotExt_sound d t2 (u ++ [c]) (by simp) ht2' hc
    simp only [ExtendableBy] at hext
    rcases hext with h0 | h1 | h2
    · exact hstep ⟨0, by decide⟩ h0
    · exact hstep ⟨1, by decide⟩ h1
    · exact hstep ⟨2, by decide⟩ h2

theorem cert_checkExt13Aux_sound :
    ∀ (k ext : Nat) (u : List (Fin 3)),
      FinSquareFree u →
      A085794Cert.checkExt13Aux (packWord u) u.length ext k = true →
      ExtendableBy u k
  | 0, _, u, hsf, _ => hsf
  | k + 1, ext, u, hsf, h => by
    unfold A085794Cert.checkExt13Aux at h
    dsimp only at h
    rcases cond_false_eq_true h with ⟨hd0, hrest⟩
    rcases cond_true_eq_true hrest with ⟨hsq, hnext⟩
    have hd_ne : Nat.mod ext 4 ≠ 0 := fun e => by
      have : Nat.beq (Nat.mod ext 4) 0 = true := (nat_beq_iff _ _).mpr e
      rw [this] at hd0; cases hd0
    have hd_lt : Nat.mod ext 4 < 4 := Nat.mod_lt ext (by omega)
    let c : Fin 3 := ⟨Nat.sub (Nat.mod ext 4) 1, by rw [nat_sub]; omega⟩
    have hsf1 : FinSquareFree (u ++ [c]) := cert_noSqFast_step hsf hsq
    have hnext' : A085794Cert.checkExt13Aux (packWord (u ++ [c])) (u ++ [c]).length (Nat.div ext 4) k = true := by
      simpa [packWord_append_singleton, List.length_append, List.length_singleton, c] using hnext
    have hext1 : ExtendableBy (u ++ [c]) k := cert_checkExt13Aux_sound k (Nat.div ext 4) (u ++ [c]) hsf1 hnext'
    simp only [ExtendableBy]
    match c, hext1 with
    | ⟨0, _⟩, he => left; exact he
    | ⟨1, _⟩, he => right; left; exact he
    | ⟨2, _⟩, he => right; right; exact he

theorem cert_checkExt13_sound {u : List (Fin 3)} {ext : Nat}
    (hsf : FinSquareFree u)
    (h : A085794Cert.checkExt13 (packWord u) u.length ext = true) :
    ExtendableBy u 13 :=
  cert_checkExt13Aux_sound 13 ext u hsf h

/-! #### 15B. Soundness of `ForcedToCF`, `AboveK1Prop`, `checkFB`, `checkTree`, `checkRoot` -/

def ForcedToCF (u : List (Fin 3)) (forced : List (Fin 3)) : Prop :=
  FinSquareFree (u ++ forced) ∧
  (∀ t (ht : t < forced.length),
    ∀ c : Fin 3, c ≠ forced[t]'ht → ¬ ExtendableBy (u ++ forced.take t ++ [c]) 3) ∧
  ∃ b1 b2 : Fin 3, b1 ≠ b2 ∧
    ExtendableBy (u ++ forced ++ [b1]) 13 ∧
    ExtendableBy (u ++ forced ++ [b2]) 13

def AboveK1Prop (x : List (Fin 3)) (k1 j1 : Nat) : Prop :=
  let N := x.length
  let x2 := x ++ x.take (N - 1)
  ∀ p, k1 < p → p ≤ 2 * N - 1 →
    ∀ (alt : Fin 3) (hp1 : p - 1 < x2.length),
      alt ≠ x2[p - 1]'hp1 →
      (∀ (h : p < x2.length), alt ≠ x2[p]'h) →
      (p = 2 * N - 1 → ∀ (h : N - 1 < x.length), alt ≠ x[N - 1]'h) →
      FinSquareFree (x2.take p ++ [alt]) →
      p - j1 ≤ 9 ∧ ¬ ExtendableBy (x2.take p ++ [alt]) 3

def PaperIIIFBProp (x : List (Fin 3)) : Prop :=
  let N := x.length
  let x2 := x ++ x.take (N - 1)
  ∃ (k1 : Nat) (altK1 : Fin 3) (j1 : Nat) (f2 : List (Fin 3)),
    1 ≤ k1 ∧ k1 ≤ 2 * N - 1 ∧ (2 * N - 1) - k1 ≤ 5 ∧
    (∀ (h : k1 < x2.length), altK1 ≠ x2[k1]'h) ∧
    (k1 = 2 * N - 1 → ∀ (h : N - 1 < x.length), altK1 ≠ x[N - 1]'h) ∧
    ExtendableBy (x2.take k1 ++ [altK1]) 13 ∧
    (1 ≤ j1 ∧ j1 < k1 ∧ (2 * N - 1) - j1 ≤ 11 ∧
      ∃ (altJ1 : Fin 3) (hj1 : j1 < x2.length),
        altJ1 ≠ x2[j1]'hj1 ∧ ExtendableBy (x2.take j1 ++ [altJ1]) 13) ∧
    AboveK1Prop x k1 j1 ∧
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
        altJ0 ≠ x2[j0]'hj0 ∧ ExtendableBy (x2.take j0 ++ [altJ0]) 13)

def PaperIIIFBProp40 (x : List (Fin 3)) : Prop :=
  let N := x.length
  let x2 := x ++ x.take (N - 1)
  ∃ (k1 : Nat) (altK1 : Fin 3),
    1 ≤ k1 ∧ k1 ≤ 2 * N - 1 ∧ (2 * N - 1) - k1 ≤ 5 ∧
    (∀ (h : k1 < x2.length), altK1 ≠ x2[k1]'h) ∧
    (k1 = 2 * N - 1 → ∀ (h : N - 1 < x.length), altK1 ≠ x[N - 1]'h) ∧
    ExtendableBy (x2.take k1 ++ [altK1]) 13

theorem cert_other3_ne_left (a b : Fin 3) : A085794Cert.other3 a b ≠ a := by
  revert a b; decide

theorem cert_other3_ne_right (a b : Fin 3) : A085794Cert.other3 a b ≠ b := by
  revert a b; decide

theorem extendableBy_of_forcedToCF {u f : List (Fin 3)} (h : ForcedToCF u f) :
    ExtendableBy u 13 := by
  rcases h with ⟨_, _, b1, _, _, he1, _⟩
  have h1 : ExtendableBy u ((f ++ [b1]).length + 13) := by
    apply extendableBy_of_prefix_extension (f ++ [b1]).length 13 u (u ++ (f ++ [b1])) (by simp)
    · intro j hj; exact List.getElem_append_left hj
    · simpa [List.append_assoc] using he1
  exact extendableBy_mono 13 ((f ++ [b1]).length + 13) u (by omega) h1

private theorem sibC_val_eq {h c x : Nat} (hh : h < 3) (hc : c < 3) (hx : x < 3)
    (hch : c ≠ h) (hxh : x ≠ h) (hxc : x ≠ c) :
    cond (Nat.beq c (c1Of h)) (c2Of h) (c1Of h) = x := by
  have hh' : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hh' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl
  all_goals first | rfl | omega

theorem cert_checkForced_sound :
    ∀ (fc : A085794Cert.ForcedCert) (u : List (Fin 3)) (bEnd lEnd : Nat),
      u.length ≥ 1 →
      FinSquareFree u →
      A085794Cert.checkForced (packWord u) u.length fc = some (bEnd, lEnd) →
      bEnd = packWord (u ++ fc.toList) ∧
      lEnd = (u ++ fc.toList).length ∧
      FinSquareFree (u ++ fc.toList) ∧
      (∀ t (ht : t < fc.toList.length),
        ∀ c : Fin 3, c ≠ fc.toList[t]'ht → ¬ ExtendableBy (u ++ fc.toList.take t ++ [c]) 3)
  | .nil, u, bEnd, lEnd, _, hsf, h => by
    simp only [A085794Cert.checkForced, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp [A085794Cert.ForcedCert.toList], by simp [A085794Cert.ForcedCert.toList],
      by simpa [A085794Cert.ForcedCert.toList] using hsf,
      fun t ht => by simp [A085794Cert.ForcedCert.toList] at ht⟩
  | .cons cNat sib rest, u, bEnd, lEnd, hu, hsf, h => by
    unfold A085794Cert.checkForced at h
    dsimp only at h
    rcases cond_option_some h with ⟨hcLe2, h⟩
    rcases cond_option_none_some h with ⟨hcNeH, h⟩
    rcases cond_option_some h with ⟨hsq, h⟩
    rcases cond_option_some h with ⟨hsib, hrec⟩
    have hcLt3 : cNat < 3 := by have := Nat.le_of_ble_eq_true hcLe2; omega
    let cF : Fin 3 := ⟨cNat, hcLt3⟩
    have htoList : (A085794Cert.ForcedCert.cons cNat sib rest).toList = cF :: rest.toList := by
      have hfEq : (if cNat == 0 then (⟨0, by decide⟩ : Fin 3) else if cNat == 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) = cF := by
        apply Fin.ext
        have hcases : cNat = 0 ∨ cNat = 1 ∨ cNat = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> simp [cF]
      change (if cNat == 0 then (⟨0, by decide⟩ : Fin 3) else if cNat == 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) :: rest.toList = cF :: rest.toList
      rw [hfEq]
    have hsf1 : FinSquareFree (u ++ [cF]) := cert_noSqFast_step hsf hsq
    have hrec' : A085794Cert.checkForced (packWord (u ++ [cF])) (u ++ [cF]).length rest = some (bEnd, lEnd) := by
      simpa [packWord_append_singleton, List.length_append, List.length_singleton, cF] using hrec
    rcases cert_checkForced_sound rest (u ++ [cF]) bEnd lEnd (by simp) hsf1 hrec' with
      ⟨hbEq, hlEq, hsfAll, hSibRest⟩
    have hmod_lt : Nat.mod (packWord u) 4 < 3 := by
      rw [nat_mod, packWord_last u hu]
      exact (u[u.length - 1]'(by omega)).isLt
    have hneH_val : cNat ≠ Nat.mod (packWord u) 4 := fun e => by
      have : Nat.beq cNat (Nat.mod (packWord u) 4) = true := (nat_beq_iff _ _).mpr e
      rw [this] at hcNeH; cases hcNeH
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [htoList, List.append_assoc] using hbEq
    · simpa [htoList, List.append_assoc] using hlEq
    · simpa [htoList, List.append_assoc] using hsfAll
    · intro t ht x hxne hxext
      cases t with
      | zero =>
        simp only [htoList, List.take_zero, List.append_nil] at hxext
        simp only [htoList, List.getElem_cons_zero] at hxne
        have hxne_val : x.val ≠ cNat := fun e => hxne (Fin.ext e)
        by_cases hxh : x.val = Nat.mod (packWord u) 4
        · exact not_finSquareFree_repeat_last hu hxh (extendableBy_zero_of 3 _ hxext)
        · have hsib_val := sibC_val_eq hmod_lt hcLt3 x.isLt hneH_val hxh hxne_val
          have hp : packWord (u ++ [x]) = Nat.add (Nat.mul (packWord u) 4)
              (cond (Nat.beq cNat (c1Of (Nat.mod (packWord u) 4)))
                (c2Of (Nat.mod (packWord u) 4)) (c1Of (Nat.mod (packWord u) 4))) := by
            rw [packWord_append_singleton, hsib_val]
          have hl : (u ++ [x]).length = Nat.add u.length 1 := by simp only [List.length_append, List.length_singleton]
          have hsib' : A085794Cert.checkNotExt (packWord (u ++ [x])) (u ++ [x]).length 3 sib = true := by
            rw [hp, hl]; exact hsib
          exact cert_checkNotExt_sound 3 sib (u ++ [x]) (by simp) hsib' hxext
      | succ t' =>
        simp only [htoList, List.take_succ_cons, List.getElem_cons_succ] at hxext hxne
        have ht' : t' < rest.toList.length := by rw [htoList] at ht; simp at ht; omega
        apply hSibRest t' ht' x hxne
        simpa [List.append_assoc] using hxext

private theorem two_children_valid {h : Nat} (hh : h < 3) :
    c1Of h < 3 ∧ c2Of h < 3 ∧ c1Of h ≠ c2Of h := by
  have : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem cert_checkStage1Leaf_sound {u : List (Fin 3)} {fc : A085794Cert.ForcedCert} {e1 e2 bEnd lEnd : Nat}
    (hu : u.length ≥ 1) (hsf : FinSquareFree u)
    (h : A085794Cert.checkStage1Leaf (packWord u) u.length fc e1 e2 = some (bEnd, lEnd)) :
    bEnd = packWord (u ++ fc.toList) ∧
    lEnd = (u ++ fc.toList).length ∧
    ForcedToCF u fc.toList := by
  unfold A085794Cert.checkStage1Leaf at h
  cases hf : A085794Cert.checkForced (packWord u) u.length fc with
  | none => rw [hf] at h; cases h
  | some p =>
    rcases p with ⟨b0, l0⟩
    rw [hf] at h
    dsimp only at h
    rcases cond_option_some h with ⟨hsq1, h⟩
    rcases cond_option_some h with ⟨he1, h⟩
    rcases cond_option_some h with ⟨hsq2, h⟩
    rcases cond_option_some h with ⟨he2, hres⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    rcases cert_checkForced_sound fc u b0 l0 hu hsf hf with ⟨rfl, rfl, hsfAll, hSib⟩
    let w := u ++ fc.toList
    have hw : w.length ≥ 1 := by simp [w]; omega
    have hmod_lt : Nat.mod (packWord w) 4 < 3 := by
      rw [nat_mod, packWord_last w hw]
      exact (w[w.length - 1]'(by omega)).isLt
    rcases two_children_valid hmod_lt with ⟨hc1lt, hc2lt, hc12ne⟩
    let b1 : Fin 3 := ⟨c1Of (Nat.mod (packWord w) 4), hc1lt⟩
    let b2 : Fin 3 := ⟨c2Of (Nat.mod (packWord w) 4), hc2lt⟩
    have hsf1 : FinSquareFree (w ++ [b1]) := cert_noSqFast_step hsfAll hsq1
    have hsf2 : FinSquareFree (w ++ [b2]) := cert_noSqFast_step hsfAll hsq2
    have he1' : ExtendableBy (w ++ [b1]) 13 := by
      have hp1 : packWord (w ++ [b1]) = Nat.add (Nat.mul (packWord w) 4) (c1Of (Nat.mod (packWord w) 4)) :=
        packWord_append_singleton w b1
      have hl1 : (w ++ [b1]).length = Nat.add w.length 1 := by simp only [List.length_append, List.length_singleton]
      exact cert_checkExt13_sound hsf1 (by rw [hp1, hl1]; exact he1)
    have he2' : ExtendableBy (w ++ [b2]) 13 := by
      have hp2 : packWord (w ++ [b2]) = Nat.add (Nat.mul (packWord w) 4) (c2Of (Nat.mod (packWord w) 4)) :=
        packWord_append_singleton w b2
      have hl2 : (w ++ [b2]).length = Nat.add w.length 1 := by simp only [List.length_append, List.length_singleton]
      exact cert_checkExt13_sound hsf2 (by rw [hp2, hl2]; exact he2)
    exact ⟨rfl, rfl, hsfAll, hSib, b1, b2, fun e => hc12ne (congrArg Fin.val e), he1', he2'⟩

theorem cert_checkStage1Node_sound {u : List (Fin 3)} {fc : A085794Cert.ForcedCert} {bEnd lEnd c1 c2 : Nat}
    (hu : u.length ≥ 1) (hsf : FinSquareFree u)
    (h : A085794Cert.checkStage1Node (packWord u) u.length fc = some (bEnd, lEnd, c1, c2)) :
    bEnd = packWord (u ++ fc.toList) ∧
    lEnd = (u ++ fc.toList).length ∧
    FinSquareFree (u ++ fc.toList) ∧
    (∀ t (ht : t < fc.toList.length),
      ∀ c : Fin 3, c ≠ fc.toList[t]'ht → ¬ ExtendableBy (u ++ fc.toList.take t ++ [c]) 3) ∧
    ∃ (hc1 : c1 < 3) (hc2 : c2 < 3),
      c1 ≠ c2 ∧
      FinSquareFree (u ++ fc.toList ++ [⟨c1, hc1⟩]) ∧
      FinSquareFree (u ++ fc.toList ++ [⟨c2, hc2⟩]) ∧
      (∀ b : Fin 3, ExtendableBy (u ++ fc.toList ++ [b]) 13 → b = ⟨c1, hc1⟩ ∨ b = ⟨c2, hc2⟩) := by
  unfold A085794Cert.checkStage1Node at h
  cases hf : A085794Cert.checkForced (packWord u) u.length fc with
  | none => rw [hf] at h; cases h
  | some p =>
    rcases p with ⟨b0, l0⟩
    rw [hf] at h
    dsimp only at h
    rcases cond_option_some h with ⟨hsq1, h⟩
    rcases cond_option_some h with ⟨hsq2, hres⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl, rfl, rfl⟩
    rcases cert_checkForced_sound fc u b0 l0 hu hsf hf with ⟨rfl, rfl, hsfAll, hSib⟩
    let w := u ++ fc.toList
    have hw : w.length ≥ 1 := by simp [w]; omega
    have hmod_lt : Nat.mod (packWord w) 4 < 3 := by
      rw [nat_mod, packWord_last w hw]
      exact (w[w.length - 1]'(by omega)).isLt
    rcases two_children_valid hmod_lt with ⟨hc1lt, hc2lt, hc12ne⟩
    let b1 : Fin 3 := ⟨c1Of (Nat.mod (packWord w) 4), hc1lt⟩
    let b2 : Fin 3 := ⟨c2Of (Nat.mod (packWord w) 4), hc2lt⟩
    have hsf1 : FinSquareFree (w ++ [b1]) := cert_noSqFast_step hsfAll hsq1
    have hsf2 : FinSquareFree (w ++ [b2]) := cert_noSqFast_step hsfAll hsq2
    refine ⟨rfl, rfl, hsfAll, hSib, hc1lt, hc2lt, hc12ne, hsf1, hsf2, ?_⟩
    intro b hb
    rcases fin3_cases_from_head hmod_lt b with hEqH | hEqC1 | hEqC2
    · exact absurd (extendableBy_zero_of 13 _ hb) (not_finSquareFree_repeat_last hw hEqH)
    · left; exact Fin.ext hEqC1
    · right; exact Fin.ext hEqC2

private theorem forbAtBit_sound {x : List (Fin 3)} (hx : x.length ≥ 2)
    {pos : Nat} (_hpos1 : 1 ≤ pos) (hpos2 : pos ≤ 2 * x.length - 1) :
    let x2 := x ++ x.take (x.length - 1)
    let f := A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length pos
    f < 3 ∧
    (∀ (h : pos < x2.length), f = (x2[pos]'h).val) ∧
    (pos = 2 * x.length - 1 → ∀ (h : x.length - 1 < x.length), f = (x[x.length - 1]'h).val) := by
  intro x2 f
  have hx2len : x2.length = 2 * x.length - 1 := by
    simp [x2, List.length_append, List.length_take]; omega
  unfold f A085794Cert.forbAtBit
  by_cases hEq : pos = x2.length
  · have hbeq : Nat.beq pos x2.length = true := (nat_beq_iff _ _).mpr hEq
    simp only [hbeq, Bool.cond_true]
    have hlast := packWord_last x (by omega)
    have hlt := (x[x.length - 1]'(by omega)).isLt
    refine ⟨by rw [nat_mod]; omega, fun h => by omega, fun _ _ => by rw [nat_mod]; exact hlast⟩
  · have hbeq : Nat.beq pos x2.length = false := by
      cases hb : Nat.beq pos x2.length
      · rfl
      · exact absurd ((nat_beq_iff _ _).mp hb) hEq
    simp only [hbeq, Bool.cond_false, A085794Cert.letterAt, pow4_eq]
    have hltPos : pos < x2.length := by omega
    have hget := packWord_getElem x2 hltPos
    have hltVal := (x2[pos]'hltPos).isLt
    refine ⟨by rw [nat_mod, nat_div, nat_sub, nat_sub]; omega,
            fun _ => by rw [nat_mod, nat_div, nat_sub, nat_sub]; exact hget,
            fun he => by omega⟩

private theorem prev_ne_forb {x : List (Fin 3)} (hx : x.length ≥ 2)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1)))
    {pos : Nat} (hpos1 : 1 ≤ pos) (hpos2 : pos ≤ 2 * x.length - 1) :
    let x2 := x ++ x.take (x.length - 1)
    let prev := Nat.mod (A085794Cert.prefBits (packWord x2) x2.length pos) 4
    let forb := A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length pos
    prev < 3 ∧ prev = (x2[pos - 1]'(by simp [x2]; omega)).val ∧ prev ≠ forb := by
  intro x2 prev forb
  have hx2len : x2.length = 2 * x.length - 1 := by simp [x2]; omega
  have hprevEq : prev = (x2[pos - 1]'(by omega)).val := by
    have hpref : A085794Cert.prefBits (packWord x2) x2.length pos = packWord (x2.take pos) := by
      unfold A085794Cert.prefBits
      rw [pow4_eq, packWord_take x2 (by omega)]
      rfl
    have hlast := packWord_last (x2.take pos) (by simp; omega)
    have hlenT : (x2.take pos).length = pos := by simp; omega
    change Nat.mod (A085794Cert.prefBits (packWord x2) x2.length pos) 4 = _
    rw [hpref, nat_mod, hlast]
    have hget : (x2.take pos)[(x2.take pos).length - 1]'(by omega) = x2[pos - 1]'(by omega) := by
      rw [List.getElem_take]; congr 1; omega
    rw [hget]
  have hprevLt : prev < 3 := by rw [hprevEq]; exact (x2[pos - 1]'(by omega)).isLt
  rcases forbAtBit_sound hx hpos1 hpos2 with ⟨_, hforbLt, hforbEnd⟩
  refine ⟨hprevLt, hprevEq, ?_⟩
  by_cases hlt : pos < x2.length
  · change prev ≠ forb
    rw [hprevEq]
    dsimp only [forb]
    rw [hforbLt hlt]
    intro heq
    rcases hfb (pos - 1) 1 (by omega) (by simp only [List.length_append, List.length_take]; omega) with ⟨k, hk, hne⟩
    have hk0 : k = 0 := by omega
    subst hk0
    apply hne
    have e1 : pos - 1 + 0 = pos - 1 := by omega
    have e2 : pos - 1 + 1 + 0 = pos := by omega
    exact Fin.ext (by simpa [e1, e2] using heq)
  · have heqEnd : pos = 2 * x.length - 1 := by omega
    change prev ≠ forb
    rw [hprevEq]
    dsimp only [forb]
    rw [hforbEnd heqEnd (by omega)]
    have hsfX : FinSquareFree x := finSquareFree_prefix hfb
    have hx2_last : x2[pos - 1]'(by omega) = x[x.length - 2]'(by omega) := by
      have h1 : x2[pos - 1]'(by omega) = (x ++ x.take (x.length - 1))[pos - 1]'(by simp; omega) := rfl
      rw [h1, List.getElem_append_right (by omega)]
      simp only [List.getElem_take]
      congr 1; omega
    rw [hx2_last]
    intro heq
    rcases hsfX (x.length - 2) 1 (by omega) (by omega) with ⟨k, hk, hne⟩
    have hk0 : k = 0 := by omega
    subst hk0
    apply hne
    have e1 : x.length - 2 + 0 = x.length - 2 := by omega
    have e2 : x.length - 2 + 1 + 0 = x.length - 1 := by omega
    exact Fin.ext (by simpa [e1, e2] using heq)

private theorem sub3_valid {a b : Nat} (ha : a < 3) (hb : b < 3) (hne : a ≠ b) :
    let c := Nat.sub 3 (Nat.add a b)
    c < 3 ∧ c ≠ a ∧ c ≠ b ∧ (∀ d : Nat, d < 3 → d ≠ a → d ≠ b → d = c) := by
  dsimp only
  rw [nat_sub, nat_add]
  exact ⟨by omega, by omega, by omega, fun d _ _ _ => by omega⟩

theorem cert_checkAltSq_sound {x : List (Fin 3)} (hx : x.length ≥ 2)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1)))
    {pos sBits sLen : Nat}
    (h : A085794Cert.checkAltSq (packWord (x ++ x.take (x.length - 1)))
          (x ++ x.take (x.length - 1)).length pos
          (A085794Cert.forbAtBit (packWord x) (packWord (x ++ x.take (x.length - 1)))
            (x ++ x.take (x.length - 1)).length pos) = some (sBits, sLen)) :
    let x2 := x ++ x.take (x.length - 1)
    ∃ alt : Fin 3,
      1 ≤ pos ∧ pos ≤ 2 * x.length - 1 ∧
      (∀ (hlt : pos < x2.length), alt ≠ x2[pos]'hlt) ∧
      (pos = 2 * x.length - 1 → ∀ (hn : x.length - 1 < x.length), alt ≠ x[x.length - 1]'hn) ∧
      sBits = packWord (x2.take pos ++ [alt]) ∧
      sLen = (x2.take pos ++ [alt]).length ∧
      FinSquareFree (x2.take pos ++ [alt]) := by
  intro x2
  have hx2len : x2.length = 2 * x.length - 1 := by simp [x2]; omega
  change A085794Cert.checkAltSq (packWord x2) x2.length pos
    (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length pos) = some (sBits, sLen) at h
  unfold A085794Cert.checkAltSq at h
  rcases cond_option_some h with ⟨hp1, h⟩
  rcases cond_option_some h with ⟨hp2, h⟩
  dsimp only at h
  rcases cond_option_some h with ⟨hsq, hres⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hres
  have hpos1 : 1 ≤ pos := Nat.le_of_ble_eq_true hp1
  have hpos2 : pos ≤ 2 * x.length - 1 := by have := Nat.le_of_ble_eq_true hp2; omega
  rcases forbAtBit_sound hx hpos1 hpos2 with ⟨hforbLt, hforbAt, hforbEnd⟩
  rcases prev_ne_forb hx hfb hpos1 hpos2 with ⟨hprevLt, _, hnePF⟩
  rcases sub3_valid hprevLt hforbLt hnePF with ⟨haltLt, _, haltNeF, _⟩
  let alt : Fin 3 := ⟨Nat.sub 3 (Nat.add (Nat.mod (A085794Cert.prefBits (packWord x2) x2.length pos) 4)
    (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length pos)), haltLt⟩
  have hpref : A085794Cert.prefBits (packWord x2) x2.length pos = packWord (x2.take pos) := by
    unfold A085794Cert.prefBits
    rw [pow4_eq, packWord_take x2 (by omega)]; rfl
  have hlenT : (x2.take pos).length = pos := by simp; omega
  have hsfPref : FinSquareFree (x2.take pos) := by
    have hsp : x2.take pos ++ x2.drop pos = x2 := List.take_append_drop pos x2
    exact finSquareFree_prefix (by rwa [hsp])
  have hsq' : A085794Cert.noSqFast (Nat.add (Nat.mul (packWord (x2.take pos)) 4) alt.val)
      (Nat.add (x2.take pos).length 1) = true := by
    rw [← hpref, hlenT]; exact hsq
  have hsfAlt : FinSquareFree (x2.take pos ++ [alt]) := cert_noSqFast_step hsfPref hsq'
  refine ⟨alt, hpos1, hpos2, ?_, ?_, ?_, ?_, hsfAlt⟩
  · intro hlt heq
    have hv := congrArg Fin.val heq
    rw [← hforbAt hlt] at hv
    exact haltNeF hv
  · intro heqEnd hn heq
    have hv := congrArg Fin.val heq
    rw [← hforbEnd heqEnd hn] at hv
    exact haltNeF hv
  · rw [packWord_append_singleton, ← hpref]; exact hres.1.symm
  · simp only [List.length_append, List.length_singleton, hlenT]; exact hres.2.symm

theorem cert_checkCFAt_sound {x : List (Fin 3)} (hx : x.length ≥ 2)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1)))
    {pos extNat : Nat}
    (h : A085794Cert.checkCFAt (packWord (x ++ x.take (x.length - 1)))
          (x ++ x.take (x.length - 1)).length pos
          (A085794Cert.forbAtBit (packWord x) (packWord (x ++ x.take (x.length - 1)))
            (x ++ x.take (x.length - 1)).length pos) extNat = true) :
    let x2 := x ++ x.take (x.length - 1)
    ∃ alt : Fin 3,
      1 ≤ pos ∧ pos ≤ 2 * x.length - 1 ∧
      (∀ (hlt : pos < x2.length), alt ≠ x2[pos]'hlt) ∧
      (pos = 2 * x.length - 1 → ∀ (hn : x.length - 1 < x.length), alt ≠ x[x.length - 1]'hn) ∧
      ExtendableBy (x2.take pos ++ [alt]) 13 := by
  intro x2
  change A085794Cert.checkCFAt (packWord x2) x2.length pos
    (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length pos) extNat = true at h
  unfold A085794Cert.checkCFAt at h
  cases ha : A085794Cert.checkAltSq (packWord x2) x2.length pos
      (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length pos) with
  | none => rw [ha] at h; cases h
  | some p =>
    rcases p with ⟨sBits, sLen⟩
    rw [ha] at h
    dsimp only at h
    rcases cert_checkAltSq_sound hx hfb ha with ⟨alt, hp1, hp2, hne1, hne2, rfl, rfl, hsfAlt⟩
    exact ⟨alt, hp1, hp2, hne1, hne2, cert_checkExt13_sound hsfAlt h⟩

theorem cert_checkAboveK1_sound {x : List (Fin 3)} (hx : x.length ≥ 2)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1))) {j1 : Nat} :
    ∀ (abv : List A085794Cert.NotExtCert) (p0 : Nat),
      1 ≤ p0 →
      A085794Cert.checkAboveK1 (packWord x) (packWord (x ++ x.take (x.length - 1)))
        (x ++ x.take (x.length - 1)).length j1 p0 abv = true →
      ∀ p, p0 ≤ p → p ≤ 2 * x.length - 1 →
        ∀ (alt : Fin 3) (hp1 : p - 1 < (x ++ x.take (x.length - 1)).length),
          alt ≠ (x ++ x.take (x.length - 1))[p - 1]'hp1 →
          (∀ (h : p < (x ++ x.take (x.length - 1)).length), alt ≠ (x ++ x.take (x.length - 1))[p]'h) →
          (p = 2 * x.length - 1 → ∀ (h : x.length - 1 < x.length), alt ≠ x[x.length - 1]'h) →
          FinSquareFree ((x ++ x.take (x.length - 1)).take p ++ [alt]) →
          p - j1 ≤ 9 ∧ ¬ ExtendableBy ((x ++ x.take (x.length - 1)).take p ++ [alt]) 3
  | [], p0, _, h, p, hpge, hple => by
    unfold A085794Cert.checkAboveK1 at h
    have hgt := Nat.le_of_ble_eq_true h
    have hx2len : (x ++ x.take (x.length - 1)).length = 2 * x.length - 1 := by simp; omega
    rw [nat_add] at hgt; omega
  | cert :: rest, p0, hp0_1, h, p, hpge, hple => by
    let x2 := x ++ x.take (x.length - 1)
    have hx2len : x2.length = 2 * x.length - 1 := by simp [x2]; omega
    unfold A085794Cert.checkAboveK1 at h
    rcases cond_true_eq_true h with ⟨hp0Le, h⟩
    dsimp only at h
    rcases cond_true_eq_true h with ⟨hokP, hrest⟩
    by_cases hpeq : p = p0
    · subst hpeq
      intro alt hp1 hnePrev hneAt hneEnd hsfAlt
      rcases forbAtBit_sound hx hp0_1 hple with ⟨hforbLt, hforbAt, hforbEnd⟩
      rcases prev_ne_forb hx hfb hp0_1 hple with ⟨hprevLt, hprevAt, hnePF⟩
      rcases sub3_valid hprevLt hforbLt hnePF with ⟨_, _, _, huniq⟩
      have halt_ne_prev : alt.val ≠ Nat.mod (A085794Cert.prefBits (packWord x2) x2.length p) 4 := by
        rw [hprevAt]; intro e; exact hnePrev (Fin.ext e)
      have halt_ne_forb : alt.val ≠ A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length p := by
        by_cases hlt : p < x2.length
        · rw [hforbAt hlt]; intro e; exact hneAt hlt (Fin.ext e)
        · rw [hforbEnd (by omega) (by omega)]; intro e; exact hneEnd (by omega) (by omega) (Fin.ext e)
      have halt_eq : alt.val = Nat.sub 3 (Nat.add
          (Nat.mod (A085794Cert.prefBits (packWord x2) x2.length p) 4)
          (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length p)) :=
        huniq alt.val alt.isLt halt_ne_prev halt_ne_forb
      have hpref : A085794Cert.prefBits (packWord x2) x2.length p = packWord (x2.take p) := by
        unfold A085794Cert.prefBits; rw [pow4_eq, packWord_take x2 (by omega)]; rfl
      have hsBits : packWord (x2.take p ++ [alt]) =
          Nat.add (Nat.mul (A085794Cert.prefBits (packWord x2) x2.length p) 4)
            (Nat.sub 3 (Nat.add (Nat.mod (A085794Cert.prefBits (packWord x2) x2.length p) 4)
              (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length p))) := by
        rw [packWord_append_singleton, ← hpref, halt_eq]
      have hsLen : (x2.take p ++ [alt]).length = Nat.add p 1 := by
        simp only [List.length_append, List.length_singleton, List.length_take, nat_add]; omega
      cases cert with
      | dead sqp =>
        dsimp only at hokP
        have hokP' : A085794Cert.hasSq (packWord (x2.take p ++ [alt])) (x2.take p ++ [alt]).length sqp = true := by
          rw [hsBits, hsLen]; exact hokP
        exact absurd hsfAlt (cert_hasSq_sound hokP')
      | br t1 t2 =>
        dsimp only at hokP
        rcases cond_true_eq_true hokP with ⟨hdist, hne⟩
        have hne' : A085794Cert.checkNotExt (packWord (x2.take p ++ [alt])) (x2.take p ++ [alt]).length 3 (.br t1 t2) = true := by
          rw [hsBits, hsLen]; exact hne
        exact ⟨Nat.le_of_ble_eq_true hdist,
               cert_checkNotExt_sound 3 (.br t1 t2) (x2.take p ++ [alt]) (by simp) hne'⟩
    · exact cert_checkAboveK1_sound hx hfb rest (p0 + 1) (by omega) hrest p (by omega) hple

private theorem packWord_x2_eq (x : List (Fin 3)) (hx : x.length ≥ 2) :
    Nat.add (Nat.mul (packWord x) (A085794Cert.pow4 (Nat.sub x.length 1))) (Nat.div (packWord x) 4) =
      packWord (x ++ x.take (x.length - 1)) := by
  rw [pow4_eq, nat_sub]
  exact (packWord_x2 x (by omega)).symm

private theorem checkFB_no_contra {x : List (Fin 3)} (hx : x.length ≥ 2)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1)))
    {dropEnd p : Nat}
    (hchk : A085794Cert.checkFB (packWord x) x.length (.no dropEnd p) = true) : False := by
  let x2 := x ++ x.take (x.length - 1)
  have hx2len : x2.length = 2 * x.length - 1 := by simp [x2]; omega
  unfold A085794Cert.checkFB at hchk
  dsimp only at hchk
  rw [packWord_x2_eq x hx, pow4_eq] at hchk
  by_cases hd : dropEnd ≤ x2.length
  · have htake : Nat.div (packWord x2) (4 ^ dropEnd) = packWord (x2.take (x2.length - dropEnd)) := by
      rw [packWord_take x2 (by omega)]
      have he : x2.length - (x2.length - dropEnd) = dropEnd := by omega
      rw [he]; rfl
    have hlenT : (x2.take (x2.length - dropEnd)).length = Nat.sub (Nat.sub (Nat.mul 2 x.length) 1) dropEnd := by
      rw [List.length_take, hx2len]
      simp only [nat_sub, nat_mul]; omega
    have hchk' : A085794Cert.hasSq (packWord (x2.take (x2.length - dropEnd)))
        (x2.take (x2.length - dropEnd)).length p = true := by
      rw [← htake, hlenT]; exact hchk
    have hsfT : FinSquareFree (x2.take (x2.length - dropEnd)) :=
      finSquareFree_prefix (by rw [List.take_append_drop]; exact hfb)
    exact cert_hasSq_sound hchk' hsfT
  · unfold A085794Cert.hasSq at hchk
    rcases cond_true_eq_true hchk with ⟨hp1, hchk⟩
    rcases cond_true_eq_true hchk with ⟨h2p, _⟩
    have h1 := Nat.le_of_ble_eq_true hp1
    have h2 := Nat.le_of_ble_eq_true h2p
    rw [nat_sub, nat_sub, nat_mul, nat_mul] at h2; omega

theorem cert_checkFB_sound {x : List (Fin 3)} {fb : A085794Cert.FBCheck}
    (hge : 2 ≤ x.length) (hle : x.length ≤ 39)
    (hchk : A085794Cert.checkFB (packWord x) x.length fb = true)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1))) :
    PaperIIIFBProp x := by
  let x2 := x ++ x.take (x.length - 1)
  have hx2len : x2.length = 2 * x.length - 1 := by simp [x2]; omega
  have hx2bits := packWord_x2_eq x hge
  cases fb with
  | no dropEnd p => exact False.elim (checkFB_no_contra hge hfb hchk)
  | ok40 k1 eK1 =>
    unfold A085794Cert.checkFB at hchk
    dsimp only at hchk
    rcases cond_true_eq_true hchk with ⟨h40, _⟩
    have := (nat_beq_iff _ _).mp h40; omega
  | okHi k1 j1 eJ1 abv f2 e21 e22 j0 eJ0 =>
    unfold A085794Cert.checkFB at hchk
    dsimp only at hchk
    have hlenEq : Nat.sub (Nat.mul 2 x.length) 1 = x2.length := by rw [nat_sub, nat_mul, hx2len]
    rw [hx2bits, hlenEq] at hchk
    rcases cond_true_eq_true hchk with ⟨hL2, hchk⟩
    rcases cond_true_eq_true hchk with ⟨h66, hchk⟩
    rcases cond_true_eq_true hchk with ⟨hj1Lt, hchk⟩
    rcases cond_true_eq_true hchk with ⟨hL6, hchk⟩
    rcases cond_true_eq_true hchk with ⟨hCFj1, hchk⟩
    rcases cond_true_eq_true hchk with ⟨hAbv, hchk⟩
    cases hAltK : A085794Cert.checkAltSq (packWord x2) x2.length k1
        (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length k1) with
    | none => rw [hAltK] at hchk; cases hchk
    | some pk =>
      rcases pk with ⟨bK1, lK1⟩
      rw [hAltK] at hchk
      dsimp only at hchk
      cases hS1 : A085794Cert.checkStage1Leaf bK1 lK1 f2 e21 e22 with
      | none => rw [hS1] at hchk; cases hchk
      | some pj =>
        rcases pj with ⟨bJ2, j2⟩
        rw [hS1] at hchk
        dsimp only at hchk
        rcases cond_true_eq_true hchk with ⟨hL1, hchk⟩
        rcases cond_true_eq_true hchk with ⟨hok35, hokJ0⟩
        rcases cert_checkAltSq_sound hge hfb hAltK with ⟨altK1, hk1_1, hk1_2, hneK1_lt, hneK1_eq, rfl, rfl, hsfK1⟩
        rcases cert_checkStage1Leaf_sound (by simp) hsfK1 hS1 with ⟨_, hj2Eq, hfc2⟩
        have hj2Val : j2 = k1 + 1 + f2.toList.length := by
          rw [hj2Eq]; simp [List.length_append, List.length_take]; omega
        rcases cert_checkCFAt_sound hge hfb hCFj1 with ⟨altJ1, hj1_1, _, hneJ1_lt, _, hextJ1⟩
        have hL2' : (2 * x.length - 1) - k1 ≤ 5 := by have := Nat.le_of_ble_eq_true hL2; rw [nat_sub] at this; omega
        have h66' : 66 ≤ 2 * x.length - ((2 * x.length - 1) - k1) := by have := Nat.le_of_ble_eq_true h66; rw [nat_sub, nat_mul, nat_sub] at this; omega
        have hj1Lt' : j1 < k1 := by have := Nat.le_of_ble_eq_true hj1Lt; rw [nat_add] at this; omega
        have hL6' : (2 * x.length - 1) - j1 ≤ 11 := by have := Nat.le_of_ble_eq_true hL6; rw [nat_sub] at this; omega
        have hL1' : k1 + 1 + f2.toList.length - j1 - 1 ≤ 11 := by
          have := Nat.le_of_ble_eq_true hL1; rw [nat_sub, nat_sub, hj2Val] at this; omega
        refine ⟨k1, altK1, j1, f2.toList, hk1_1, hk1_2, hL2', hneK1_lt, hneK1_eq,
          extendableBy_of_forcedToCF hfc2,
          ⟨hj1_1, hj1Lt', hL6', altJ1, by simp; omega, hneJ1_lt (by simp; omega), hextJ1⟩,
          fun p hpgt hple => cert_checkAboveK1_sound hge hfb abv (k1 + 1) (by omega) hAbv p (by omega) hple,
          hL1', ?_, fun h41 => by omega, hfc2, fun hlt => by omega, ?_⟩
        · intro hx35
          have hb35 : Nat.ble x.length 35 = true := Nat.ble_eq_true_of_le hx35
          simp only [hb35, Bool.cond_true] at hok35
          rcases cond_true_eq_true hok35 with ⟨h1, h2⟩
          have h1' := Nat.le_of_ble_eq_true h1
          have h2' := Nat.le_of_ble_eq_true h2
          rw [nat_sub, nat_sub, hj2Val] at h1'
          rw [nat_sub] at h2'
          omega
        · intro hlt66 hgt12
          have hb66 : Nat.ble 66 (Nat.sub (Nat.mul 2 x.length) (Nat.sub x2.length j1)) = false := by
            cases hb : Nat.ble 66 (Nat.sub (Nat.mul 2 x.length) (Nat.sub x2.length j1))
            · rfl
            · have := Nat.le_of_ble_eq_true hb; rw [nat_sub, nat_mul, nat_sub] at this; omega
          have hb12 : Nat.ble j2 12 = false := by
            cases hb : Nat.ble j2 12
            · rfl
            · have := Nat.le_of_ble_eq_true hb; omega
          simp only [hb66, hb12, Bool.cond_false] at hokJ0
          rcases cond_true_eq_true hokJ0 with ⟨hj0_1, hokJ0⟩
          rcases cond_true_eq_true hokJ0 with ⟨hj0_lt, hokJ0⟩
          rcases cond_true_eq_true hokJ0 with ⟨hL5, hCFj0⟩
          rcases cert_checkCFAt_sound hge hfb hCFj0 with ⟨altJ0, _, _, hneJ0_lt, _, hextJ0⟩
          have hj0_1' := Nat.le_of_ble_eq_true hj0_1
          have hj0_lt' := Nat.le_of_ble_eq_true hj0_lt
          have hL5' := Nat.le_of_ble_eq_true hL5
          rw [nat_add] at hj0_lt'
          rw [nat_sub, nat_sub, hj2Val] at hL5'
          exact ⟨j0, altJ0, by simp; omega, hj0_1', by omega, by omega, hneJ0_lt (by simp; omega), hextJ0⟩
  | okLo k1 j1 eJ1 abv f2 f3 e31 e32 f4 e41 e42 j0 eJ0 =>
    unfold A085794Cert.checkFB at hchk
    dsimp only at hchk
    have hlenEq : Nat.sub (Nat.mul 2 x.length) 1 = x2.length := by rw [nat_sub, nat_mul, hx2len]
    rw [hx2bits, hlenEq] at hchk
    rcases cond_true_eq_true hchk with ⟨hL2, hchk⟩
    rcases cond_true_eq_true hchk with ⟨hj1Lt, hchk⟩
    rcases cond_true_eq_true hchk with ⟨hL6, hchk⟩
    rcases cond_true_eq_true hchk with ⟨hCFj1, hchk⟩
    rcases cond_true_eq_true hchk with ⟨hAbv, hchk⟩
    cases hAltK : A085794Cert.checkAltSq (packWord x2) x2.length k1
        (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length k1) with
    | none => rw [hAltK] at hchk; cases hchk
    | some pk =>
      rcases pk with ⟨bK1, lK1⟩
      rw [hAltK] at hchk
      dsimp only at hchk
      cases hS1 : A085794Cert.checkStage1Node bK1 lK1 f2 with
      | none => rw [hS1] at hchk; cases hchk
      | some pj =>
        rcases pj with ⟨bJ2, j2, c1, c2⟩
        rw [hS1] at hchk
        dsimp only at hchk
        rcases cond_true_eq_true hchk with ⟨hokBounds, hchk⟩
        cases hS3 : A085794Cert.checkStage1Leaf (Nat.add (Nat.mul bJ2 4) c1) (Nat.add j2 1) f3 e31 e32 with
        | none => rw [hS3] at hchk; cases hchk
        | some p3 =>
          rcases p3 with ⟨b3, j3⟩
          rw [hS3] at hchk
          dsimp only at hchk
          rcases cond_true_eq_true hchk with ⟨hL3, hchk⟩
          cases hS4 : A085794Cert.checkStage1Leaf (Nat.add (Nat.mul bJ2 4) c2) (Nat.add j2 1) f4 e41 e42 with
          | none => rw [hS4] at hchk; cases hchk
          | some p4 =>
            rcases p4 with ⟨b4, j4⟩
            rw [hS4] at hchk
            dsimp only at hchk
            rcases cond_true_eq_true hchk with ⟨hL4, hokJ0⟩
            rcases cert_checkAltSq_sound hge hfb hAltK with ⟨altK1, hk1_1, hk1_2, hneK1_lt, hneK1_eq, rfl, rfl, hsfK1⟩
            rcases cert_checkStage1Node_sound (by simp) hsfK1 hS1 with
              ⟨rfl, rfl, hsf2, hSib2, hc1lt, hc2lt, hc12ne, hsfC1, hsfC2, hOnlyC12⟩
            let wJ2 := x2.take k1 ++ [altK1] ++ f2.toList
            let b1 : Fin 3 := ⟨c1, hc1lt⟩
            let b2 : Fin 3 := ⟨c2, hc2lt⟩
            have hS3' : A085794Cert.checkStage1Leaf (packWord (wJ2 ++ [b1])) (wJ2 ++ [b1]).length f3 e31 e32 = some (b3, j3) := by
              have hp : packWord (wJ2 ++ [b1]) = Nat.add (Nat.mul (packWord wJ2) 4) c1 := packWord_append_singleton wJ2 b1
              have hl : (wJ2 ++ [b1]).length = Nat.add wJ2.length 1 := by simp only [List.length_append, List.length_singleton]
              rw [hp, hl]; exact hS3
            have hS4' : A085794Cert.checkStage1Leaf (packWord (wJ2 ++ [b2])) (wJ2 ++ [b2]).length f4 e41 e42 = some (b4, j4) := by
              have hp : packWord (wJ2 ++ [b2]) = Nat.add (Nat.mul (packWord wJ2) 4) c2 := packWord_append_singleton wJ2 b2
              have hl : (wJ2 ++ [b2]).length = Nat.add wJ2.length 1 := by simp only [List.length_append, List.length_singleton]
              rw [hp, hl]; exact hS4
            rcases cert_checkStage1Leaf_sound (by simp; omega) hsfC1 hS3' with ⟨_, hj3Eq, hfc3⟩
            rcases cert_checkStage1Leaf_sound (by simp; omega) hsfC2 hS4' with ⟨_, hj4Eq, hfc4⟩
            have hfc2 : ForcedToCF (x2.take k1 ++ [altK1]) f2.toList :=
              ⟨hsf2, hSib2, b1, b2, fun e => hc12ne (congrArg Fin.val e),
               extendableBy_of_forcedToCF hfc3, extendableBy_of_forcedToCF hfc4⟩
            have hj2Val : wJ2.length = k1 + 1 + f2.toList.length := by
              simp [wJ2, List.length_append, List.length_take]; omega
            have hj3Val : j3 = (k1 + 1 + f2.toList.length) + 1 + f3.toList.length := by
              rw [hj3Eq]; simp [List.length_append, List.length_take]; omega
            have hj4Val : j4 = (k1 + 1 + f2.toList.length) + 1 + f4.toList.length := by
              rw [hj4Eq]; simp [List.length_append, List.length_take]; omega
            rcases cond_true_eq_true hokBounds with ⟨hL1, hokBounds⟩
            rcases cond_true_eq_true hokBounds with ⟨hok35, hok41⟩
            rcases cert_checkCFAt_sound hge hfb hCFj1 with ⟨altJ1, hj1_1, _, hneJ1_lt, _, hextJ1⟩
            have hL2' : (2 * x.length - 1) - k1 ≤ 5 := by have := Nat.le_of_ble_eq_true hL2; rw [nat_sub] at this; omega
            have hj1Lt' : j1 < k1 := by have := Nat.le_of_ble_eq_true hj1Lt; rw [nat_add] at this; omega
            have hL6' : (2 * x.length - 1) - j1 ≤ 11 := by have := Nat.le_of_ble_eq_true hL6; rw [nat_sub] at this; omega
            have hL1' : k1 + 1 + f2.toList.length - j1 - 1 ≤ 11 := by
              have := Nat.le_of_ble_eq_true hL1; rw [nat_sub, nat_sub] at this
              change wJ2.length - j1 - 1 ≤ 11 at this; rw [hj2Val] at this; omega
            refine ⟨k1, altK1, j1, f2.toList, hk1_1, hk1_2, hL2', hneK1_lt, hneK1_eq,
              extendableBy_of_forcedToCF hfc2,
              ⟨hj1_1, hj1Lt', hL6', altJ1, by simp; omega, hneJ1_lt (by simp; omega), hextJ1⟩,
              fun p hpgt hple => cert_checkAboveK1_sound hge hfb abv (k1 + 1) (by omega) hAbv p (by omega) hple,
              hL1', ?_, ?_, hfc2, ?_, ?_⟩
            · intro hx35
              have hb35 : Nat.ble x.length 35 = true := Nat.ble_eq_true_of_le hx35
              simp only [hb35, Bool.cond_true] at hok35
              rcases cond_true_eq_true hok35 with ⟨h1, h2⟩
              have h1' := Nat.le_of_ble_eq_true h1
              have h2' := Nat.le_of_ble_eq_true h2
              rw [nat_sub, nat_sub] at h1'
              change wJ2.length - j1 - 1 ≤ 8 at h1'; rw [hj2Val] at h1'
              rw [nat_sub] at h2'
              omega
            · intro hx41
              have hb41 : Nat.ble (Nat.sub (Nat.mul 2 x.length) (Nat.sub x2.length k1)) 41 = true :=
                Nat.ble_eq_true_of_le (by rw [nat_sub, nat_mul, nat_sub]; omega)
              simp only [hb41, Bool.cond_true] at hok41
              have h1' := Nat.le_of_ble_eq_true hok41
              rw [nat_sub, nat_sub] at h1'
              change wJ2.length - j1 - 1 ≤ 7 at h1'; rw [hj2Val] at h1'
              omega
            · intro _ b hb
              rcases hOnlyC12 b hb with rfl | rfl
              · have hL3' := Nat.le_of_ble_eq_true hL3
                rw [nat_sub, nat_sub, hj3Val] at hL3'
                exact ⟨f3.toList, by omega, hfc3⟩
              · have hL4' := Nat.le_of_ble_eq_true hL4
                rw [nat_sub, nat_sub, hj4Val] at hL4'
                exact ⟨f4.toList, by omega, hfc4⟩
            · intro hlt66 hgt12
              have hb66 : Nat.ble 66 (Nat.sub (Nat.mul 2 x.length) (Nat.sub x2.length j1)) = false := by
                cases hb : Nat.ble 66 (Nat.sub (Nat.mul 2 x.length) (Nat.sub x2.length j1))
                · rfl
                · have := Nat.le_of_ble_eq_true hb; rw [nat_sub, nat_mul, nat_sub] at this; omega
              have hb12 : Nat.ble (x2.take k1 ++ [altK1] ++ f2.toList).length 12 = false := by
                cases hb : Nat.ble (x2.take k1 ++ [altK1] ++ f2.toList).length 12
                · rfl
                · have := Nat.le_of_ble_eq_true hb
                  change wJ2.length ≤ 12 at this; rw [hj2Val] at this; omega
              have hokJ0' : cond (Nat.ble (x2.take k1 ++ [altK1] ++ f2.toList).length 12) true
                (cond (Nat.ble 1 j0) (cond (Nat.ble (Nat.add j0 1) j1)
                  (cond (Nat.ble (Nat.sub (Nat.sub (x2.take k1 ++ [altK1] ++ f2.toList).length j0) 1) 12)
                    (A085794Cert.checkCFAt (packWord x2) x2.length j0
                      (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length j0) eJ0) false) false) false) = true := by
                simp only [hb66, Bool.cond_false] at hokJ0; exact hokJ0
              rw [hb12] at hokJ0'
              dsimp only [Bool.cond_false] at hokJ0'
              rcases cond_true_eq_true hokJ0' with ⟨hj0_1, hokJ0'⟩
              rcases cond_true_eq_true hokJ0' with ⟨hj0_lt, hokJ0'⟩
              rcases cond_true_eq_true hokJ0' with ⟨hL5, hCFj0⟩
              rcases cert_checkCFAt_sound hge hfb hCFj0 with ⟨altJ0, _, _, hneJ0_lt, _, hextJ0⟩
              have hj0_1' := Nat.le_of_ble_eq_true hj0_1
              have hj0_lt' := Nat.le_of_ble_eq_true hj0_lt
              have hL5' := Nat.le_of_ble_eq_true hL5
              rw [nat_add] at hj0_lt'
              rw [nat_sub, nat_sub] at hL5'
              change wJ2.length - j0 - 1 ≤ 12 at hL5'; rw [hj2Val] at hL5'
              exact ⟨j0, altJ0, by simp; omega, hj0_1', by omega, by omega, hneJ0_lt (by simp; omega), hextJ0⟩

theorem cert_checkFB40_sound {x : List (Fin 3)} {fb : A085794Cert.FBCheck}
    (h40 : x.length = 40)
    (hchk : A085794Cert.checkFB (packWord x) x.length fb = true)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1))) :
    PaperIIIFBProp40 x := by
  let x2 := x ++ x.take (x.length - 1)
  have hx2len : x2.length = 2 * x.length - 1 := by simp [x2]; omega
  have hx2bits := packWord_x2_eq x (by omega)
  have hlenEq : Nat.sub (Nat.mul 2 x.length) 1 = x2.length := by rw [nat_sub, nat_mul, hx2len]
  cases fb with
  | no dropEnd p => exact False.elim (checkFB_no_contra (by omega) hfb hchk)
  | ok40 k1 eK1 =>
    unfold A085794Cert.checkFB at hchk
    dsimp only at hchk
    rw [hx2bits, hlenEq] at hchk
    rcases cond_true_eq_true hchk with ⟨_, hchk⟩
    rcases cond_true_eq_true hchk with ⟨hL2, hCF⟩
    rcases cert_checkCFAt_sound (by omega) hfb hCF with ⟨altK1, hk1_1, hk1_2, hneK1_lt, hneK1_eq, hextK1⟩
    exact ⟨k1, altK1, hk1_1, hk1_2, by have := Nat.le_of_ble_eq_true hL2; rw [nat_sub] at this; omega,
           hneK1_lt, hneK1_eq, hextK1⟩
  | okHi k1 _ _ _ f2 e21 e22 _ _ =>
    unfold A085794Cert.checkFB at hchk
    dsimp only at hchk
    rw [hx2bits, hlenEq] at hchk
    rcases cond_true_eq_true hchk with ⟨hL2, hchk⟩
    rcases cond_true_eq_true hchk with ⟨_, hchk⟩
    rcases cond_true_eq_true hchk with ⟨_, hchk⟩
    rcases cond_true_eq_true hchk with ⟨_, hchk⟩
    rcases cond_true_eq_true hchk with ⟨_, hchk⟩
    rcases cond_true_eq_true hchk with ⟨_, hchk⟩
    cases hAltK : A085794Cert.checkAltSq (packWord x2) x2.length k1
        (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length k1) with
    | none => rw [hAltK] at hchk; cases hchk
    | some pk =>
      rcases pk with ⟨bK1, lK1⟩
      rw [hAltK] at hchk
      dsimp only at hchk
      cases hS1 : A085794Cert.checkStage1Leaf bK1 lK1 f2 e21 e22 with
      | none => rw [hS1] at hchk; cases hchk
      | some _ =>
        rcases cert_checkAltSq_sound (by omega) hfb hAltK with ⟨altK1, hk1_1, hk1_2, hneK1_lt, hneK1_eq, rfl, rfl, hsfK1⟩
        rcases cert_checkStage1Leaf_sound (by simp) hsfK1 hS1 with ⟨_, _, hfc2⟩
        exact ⟨k1, altK1, hk1_1, hk1_2, by have := Nat.le_of_ble_eq_true hL2; rw [nat_sub] at this; omega,
               hneK1_lt, hneK1_eq, extendableBy_of_forcedToCF hfc2⟩
  | okLo k1 _ _ _ f2 f3 e31 e32 _ _ _ _ _ =>
    unfold A085794Cert.checkFB at hchk
    dsimp only at hchk
    rw [hx2bits, hlenEq] at hchk
    rcases cond_true_eq_true hchk with ⟨hL2, hchk⟩
    rcases cond_true_eq_true hchk with ⟨_, hchk⟩
    rcases cond_true_eq_true hchk with ⟨_, hchk⟩
    rcases cond_true_eq_true hchk with ⟨_, hchk⟩
    rcases cond_true_eq_true hchk with ⟨_, hchk⟩
    cases hAltK : A085794Cert.checkAltSq (packWord x2) x2.length k1
        (A085794Cert.forbAtBit (packWord x) (packWord x2) x2.length k1) with
    | none => rw [hAltK] at hchk; cases hchk
    | some pk =>
      rcases pk with ⟨bK1, lK1⟩
      rw [hAltK] at hchk
      dsimp only at hchk
      cases hS1 : A085794Cert.checkStage1Node bK1 lK1 f2 with
      | none => rw [hS1] at hchk; cases hchk
      | some pj =>
        rcases pj with ⟨bJ2, j2, c1, c2⟩
        rw [hS1] at hchk
        dsimp only at hchk
        rcases cond_true_eq_true hchk with ⟨_, hchk⟩
        cases hS3 : A085794Cert.checkStage1Leaf (Nat.add (Nat.mul bJ2 4) c1) (Nat.add j2 1) f3 e31 e32 with
        | none => rw [hS3] at hchk; cases hchk
        | some p3 =>
          rcases cert_checkAltSq_sound (by omega) hfb hAltK with ⟨altK1, hk1_1, hk1_2, hneK1_lt, hneK1_eq, rfl, rfl, hsfK1⟩
          rcases cert_checkStage1Node_sound (by simp) hsfK1 hS1 with ⟨rfl, rfl, _, _, hc1lt, _, _, hsfC1, _, _⟩
          let b1 : Fin 3 := ⟨c1, hc1lt⟩
          have hS3' : A085794Cert.checkStage1Leaf (packWord ((x2.take k1 ++ [altK1] ++ f2.toList) ++ [b1]))
              ((x2.take k1 ++ [altK1] ++ f2.toList) ++ [b1]).length f3 e31 e32 = some p3 := by
            have hp : packWord ((x2.take k1 ++ [altK1] ++ f2.toList) ++ [b1]) =
                Nat.add (Nat.mul (packWord (x2.take k1 ++ [altK1] ++ f2.toList)) 4) c1 :=
              packWord_append_singleton _ b1
            have hl : ((x2.take k1 ++ [altK1] ++ f2.toList) ++ [b1]).length =
                Nat.add (x2.take k1 ++ [altK1] ++ f2.toList).length 1 := by
              simp only [List.length_append, List.length_singleton]
            rw [hp, hl]; exact hS3
          rcases cert_checkStage1Leaf_sound (by simp; omega) hsfC1 hS3' with ⟨_, _, hfc3⟩
          have he1 := extendableBy_of_forcedToCF hfc3
          have h1 : ExtendableBy (x2.take k1 ++ [altK1]) ((f2.toList ++ [b1]).length + 13) := by
            apply extendableBy_of_prefix_extension (f2.toList ++ [b1]).length 13
              (x2.take k1 ++ [altK1]) ((x2.take k1 ++ [altK1]) ++ (f2.toList ++ [b1])) (List.length_append)
            · intro j hj; exact List.getElem_append_left hj
            · simpa [List.append_assoc] using he1
          exact ⟨k1, altK1, hk1_1, hk1_2, by have := Nat.le_of_ble_eq_true hL2; rw [nat_sub] at this; omega,
                 hneK1_lt, hneK1_eq, extendableBy_mono 13 ((f2.toList ++ [b1]).length + 13) _ (by omega) h1⟩

private theorem step_next_letter {u : List (Fin 3)} {c : Fin 3} (hu : u.length ≥ 1)
    (hsf : FinSquareFree (u ++ [c])) :
    packWord (u ++ [c]) = Nat.add (Nat.mul (packWord u) 4) (c1Of (Nat.mod (packWord u) 4)) ∨
    packWord (u ++ [c]) = Nat.add (Nat.mul (packWord u) 4) (c2Of (Nat.mod (packWord u) 4)) := by
  have hmod_lt : Nat.mod (packWord u) 4 < 3 := by
    rw [nat_mod, packWord_last u hu]
    exact (u[u.length - 1]'(by omega)).isLt
  rcases fin3_cases_from_head hmod_lt c with hEqH | hEqC1 | hEqC2
  · exact absurd hsf (not_finSquareFree_repeat_last hu hEqH)
  · left; rw [packWord_append_singleton, hEqC1]
  · right; rw [packWord_append_singleton, hEqC2]

theorem cert_checkTree_sound :
    ∀ (ext u : List (Fin 3)) (t : A085794Cert.CertTree),
      u.length ≥ 2 →
      A085794Cert.checkTree (packWord u) u.length t = true →
      FinSquareFree (u ++ ext) →
      (u ++ ext).length ≤ 39 →
      FinSquareFree ((u ++ ext) ++ (u ++ ext).take ((u ++ ext).length - 1)) →
      PaperIIIFBProp (u ++ ext)
  | _, _, .sq _, _, hchk, hsf, _, _ =>
    absurd (finSquareFree_prefix hsf) (cert_hasSq_sound hchk)
  | _, u, .lf _, _, hchk, _, hle, _ => by
    unfold A085794Cert.checkTree at hchk
    rcases cond_true_eq_true hchk with ⟨h40, _⟩
    have := (nat_beq_iff _ _).mp h40
    simp at hle; omega
  | [], u, .nd fb _ _, hu, hchk, _, hle, hfb => by
    unfold A085794Cert.checkTree at hchk
    rcases cond_true_eq_true hchk with ⟨hfbOk, _⟩
    simp only [List.append_nil] at hle hfb ⊢
    exact cert_checkFB_sound hu hle hfbOk hfb
  | c :: rest, u, .nd _ cA cB, hu, hchk, hsf, hle, hfb => by
    unfold A085794Cert.checkTree at hchk
    rcases cond_true_eq_true hchk with ⟨_, hch⟩
    dsimp only at hch
    rcases cond_true_eq_true hch with ⟨hA, hB⟩
    have hsf1 : FinSquareFree (u ++ [c]) :=
      finSquareFree_prefix (by simpa [List.append_assoc] using hsf)
    have hlen1 : (u ++ [c]).length = Nat.add u.length 1 := by simp only [List.length_append, List.length_singleton]
    have hEq : u ++ (c :: rest) = (u ++ [c]) ++ rest := by simp [List.append_assoc]
    rw [hEq] at hsf hle hfb ⊢
    rcases step_next_letter (by omega) hsf1 with hC1 | hC2
    · have hA' : A085794Cert.checkTree (packWord (u ++ [c])) (u ++ [c]).length cA = true := by rw [hC1, hlen1]; exact hA
      exact cert_checkTree_sound rest (u ++ [c]) cA (by simp; omega) hA' hsf hle hfb
    · have hB' : A085794Cert.checkTree (packWord (u ++ [c])) (u ++ [c]).length cB = true := by rw [hC2, hlen1]; exact hB
      exact cert_checkTree_sound rest (u ++ [c]) cB (by simp; omega) hB' hsf hle hfb

theorem cert_checkTree_sound40 :
    ∀ (ext u : List (Fin 3)) (t : A085794Cert.CertTree),
      u.length ≥ 2 →
      A085794Cert.checkTree (packWord u) u.length t = true →
      FinSquareFree (u ++ ext) →
      (u ++ ext).length = 40 →
      FinSquareFree ((u ++ ext) ++ (u ++ ext).take ((u ++ ext).length - 1)) →
      PaperIIIFBProp40 (u ++ ext)
  | _, _, .sq _, _, hchk, hsf, _, _ =>
    absurd (finSquareFree_prefix hsf) (cert_hasSq_sound hchk)
  | ext, u, .lf fb, _, hchk, _, h40, hfb => by
    unfold A085794Cert.checkTree at hchk
    rcases cond_true_eq_true hchk with ⟨hu40, hfbOk⟩
    have huEq : u.length = 40 := (nat_beq_iff _ _).mp hu40
    have hextNil : ext = [] := by
      cases ext with
      | nil => rfl
      | cons _ _ => simp at h40; omega
    subst hextNil
    simp only [List.append_nil] at h40 hfb ⊢
    exact cert_checkFB40_sound h40 hfbOk hfb
  | [], u, .nd fb _ _, _, hchk, _, h40, hfb => by
    unfold A085794Cert.checkTree at hchk
    rcases cond_true_eq_true hchk with ⟨hfbOk, _⟩
    simp only [List.append_nil] at h40 hfb ⊢
    exact cert_checkFB40_sound h40 hfbOk hfb
  | c :: rest, u, .nd _ cA cB, hu, hchk, hsf, h40, hfb => by
    unfold A085794Cert.checkTree at hchk
    rcases cond_true_eq_true hchk with ⟨_, hch⟩
    dsimp only at hch
    rcases cond_true_eq_true hch with ⟨hA, hB⟩
    have hsf1 : FinSquareFree (u ++ [c]) :=
      finSquareFree_prefix (by simpa [List.append_assoc] using hsf)
    have hlen1 : (u ++ [c]).length = Nat.add u.length 1 := by simp only [List.length_append, List.length_singleton]
    have hEq : u ++ (c :: rest) = (u ++ [c]) ++ rest := by simp [List.append_assoc]
    rw [hEq] at hsf h40 hfb ⊢
    rcases step_next_letter (by omega) hsf1 with hC1 | hC2
    · have hA' : A085794Cert.checkTree (packWord (u ++ [c])) (u ++ [c]).length cA = true := by rw [hC1, hlen1]; exact hA
      exact cert_checkTree_sound40 rest (u ++ [c]) cA (by simp; omega) hA' hsf h40 hfb
    · have hB' : A085794Cert.checkTree (packWord (u ++ [c])) (u ++ [c]).length cB = true := by rw [hC2, hlen1]; exact hB
      exact cert_checkTree_sound40 rest (u ++ [c]) cB (by simp; omega) hB' hsf h40 hfb

theorem cert_checkRoot_sound (subOk : Nat → Nat → Nat → Bool)
    (hSub : ∀ (idx : Nat) (ext u : List (Fin 3)),
      u.length ≥ 2 →
      subOk idx (packWord u) u.length = true →
      FinSquareFree (u ++ ext) →
      (u ++ ext).length ≤ 39 →
      FinSquareFree ((u ++ ext) ++ (u ++ ext).take ((u ++ ext).length - 1)) →
      PaperIIIFBProp (u ++ ext)) :
    ∀ (ext u : List (Fin 3)) (r : A085794Cert.CertRoot),
      u.length ≥ 2 →
      A085794Cert.checkRoot subOk (packWord u) u.length r = true →
      FinSquareFree (u ++ ext) →
      (u ++ ext).length ≤ 39 →
      FinSquareFree ((u ++ ext) ++ (u ++ ext).take ((u ++ ext).length - 1)) →
      PaperIIIFBProp (u ++ ext)
  | _, _, .rsq _, _, hchk, hsf, _, _ =>
    absurd (finSquareFree_prefix hsf) (cert_hasSq_sound hchk)
  | ext, u, .sub idx, hu, hchk, hsf, hle, hfb =>
    hSub idx ext u hu hchk hsf hle hfb
  | [], u, .rnd fb _ _, hu, hchk, _, hle, hfb => by
    unfold A085794Cert.checkRoot at hchk
    rcases cond_true_eq_true hchk with ⟨hfbOk, _⟩
    simp only [List.append_nil] at hle hfb ⊢
    exact cert_checkFB_sound hu hle hfbOk hfb
  | c :: rest, u, .rnd _ cA cB, hu, hchk, hsf, hle, hfb => by
    unfold A085794Cert.checkRoot at hchk
    rcases cond_true_eq_true hchk with ⟨_, hch⟩
    dsimp only at hch
    rcases cond_true_eq_true hch with ⟨hA, hB⟩
    have hsf1 : FinSquareFree (u ++ [c]) :=
      finSquareFree_prefix (by simpa [List.append_assoc] using hsf)
    have hlen1 : (u ++ [c]).length = Nat.add u.length 1 := by simp only [List.length_append, List.length_singleton]
    have hEq : u ++ (c :: rest) = (u ++ [c]) ++ rest := by simp [List.append_assoc]
    rw [hEq] at hsf hle hfb ⊢
    rcases step_next_letter (by omega) hsf1 with hC1 | hC2
    · have hA' : A085794Cert.checkRoot subOk (packWord (u ++ [c])) (u ++ [c]).length cA = true := by rw [hC1, hlen1]; exact hA
      exact cert_checkRoot_sound subOk hSub rest (u ++ [c]) cA (by simp; omega) hA' hsf hle hfb
    · have hB' : A085794Cert.checkRoot subOk (packWord (u ++ [c])) (u ++ [c]).length cB = true := by rw [hC2, hlen1]; exact hB
      exact cert_checkRoot_sound subOk hSub rest (u ++ [c]) cB (by simp; omega) hB' hsf hle hfb

theorem cert_checkRoot_sound40 (subOk : Nat → Nat → Nat → Bool)
    (hSub : ∀ (idx : Nat) (ext u : List (Fin 3)),
      u.length ≥ 2 →
      subOk idx (packWord u) u.length = true →
      FinSquareFree (u ++ ext) →
      (u ++ ext).length = 40 →
      FinSquareFree ((u ++ ext) ++ (u ++ ext).take ((u ++ ext).length - 1)) →
      PaperIIIFBProp40 (u ++ ext)) :
    ∀ (ext u : List (Fin 3)) (r : A085794Cert.CertRoot),
      u.length ≥ 2 →
      A085794Cert.checkRoot subOk (packWord u) u.length r = true →
      FinSquareFree (u ++ ext) →
      (u ++ ext).length = 40 →
      FinSquareFree ((u ++ ext) ++ (u ++ ext).take ((u ++ ext).length - 1)) →
      PaperIIIFBProp40 (u ++ ext)
  | _, _, .rsq _, _, hchk, hsf, _, _ =>
    absurd (finSquareFree_prefix hsf) (cert_hasSq_sound hchk)
  | ext, u, .sub idx, hu, hchk, hsf, h40, hfb =>
    hSub idx ext u hu hchk hsf h40 hfb
  | [], u, .rnd fb _ _, _, hchk, _, h40, hfb => by
    unfold A085794Cert.checkRoot at hchk
    rcases cond_true_eq_true hchk with ⟨hfbOk, _⟩
    simp only [List.append_nil] at h40 hfb ⊢
    exact cert_checkFB40_sound h40 hfbOk hfb
  | c :: rest, u, .rnd _ cA cB, hu, hchk, hsf, h40, hfb => by
    unfold A085794Cert.checkRoot at hchk
    rcases cond_true_eq_true hchk with ⟨_, hch⟩
    dsimp only at hch
    rcases cond_true_eq_true hch with ⟨hA, hB⟩
    have hsf1 : FinSquareFree (u ++ [c]) :=
      finSquareFree_prefix (by simpa [List.append_assoc] using hsf)
    have hlen1 : (u ++ [c]).length = Nat.add u.length 1 := by simp only [List.length_append, List.length_singleton]
    have hEq : u ++ (c :: rest) = (u ++ [c]) ++ rest := by simp [List.append_assoc]
    rw [hEq] at hsf h40 hfb ⊢
    rcases step_next_letter (by omega) hsf1 with hC1 | hC2
    · have hA' : A085794Cert.checkRoot subOk (packWord (u ++ [c])) (u ++ [c]).length cA = true := by rw [hC1, hlen1]; exact hA
      exact cert_checkRoot_sound40 subOk hSub rest (u ++ [c]) cA (by simp; omega) hA' hsf h40 hfb
    · have hB' : A085794Cert.checkRoot subOk (packWord (u ++ [c])) (u ++ [c]).length cB = true := by rw [hC2, hlen1]; exact hB
      exact cert_checkRoot_sound40 subOk hSub rest (u ++ [c]) cB (by simp; omega) hB' hsf h40 hfb

/-- Complete kernel-checked certificate theorem for all valid fixing blocks starting with `[0, 1]` (`2 ≤ N ≤ 39`). -/
theorem paperIII_cert_01 {x : List (Fin 3)}
    (hge : 2 ≤ x.length) (hle : x.length ≤ 39)
    (h0 : x[0]'(by omega) = 0) (h1 : x[1]'(by omega) = 1)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1))) :
    PaperIIIFBProp x := by
  have hxEq : x = ([0, 1] : List (Fin 3)) ++ x.drop 2 := by
    cases x with
    | nil => simp at hge
    | cons a tl =>
      cases tl with
      | nil => simp at hge
      | cons b rest =>
        simp at h0 h1
        subst h0; subst h1; rfl
  have hsf : FinSquareFree x := finSquareFree_prefix hfb
  rw [hxEq] at hsf hfb ⊢
  refine cert_checkRoot_sound _ (fun i ext u hu hleaf hsf' hle' hfb' => ?_)
    (x.drop 2) [0, 1] A085794Cert.tree_root (by decide)
    A085794Cert.tree_root_ok hsf (by simp; omega) hfb
  rcases cond_true_eq_true hleaf with ⟨hiLt, hleaf⟩
  rcases cond_true_eq_true hleaf with ⟨hBits, hDep⟩
  have hi : i < 76 := by have := Nat.le_of_ble_eq_true hiLt; rw [nat_add] at this; omega
  have hbEq : packWord u = A085794Cert.root14Bits i := (nat_beq_iff _ _).mp hBits
  have hdEq : u.length = 14 := (nat_beq_iff _ _).mp hDep
  have hTopOk := A085794Cert.subTop_ok i hi
  rw [← hbEq, ← hdEq] at hTopOk
  refine cert_checkRoot_sound _ (fun k ext2 u2 hu2 hleaf2 hsf2 hle2 hfb2 => ?_)
    ext u (A085794Cert.subTop i) hu hTopOk hsf' hle' hfb'
  rcases cond_true_eq_true hleaf2 with ⟨hkLt, hleaf2⟩
  rcases cond_true_eq_true hleaf2 with ⟨hBits2, hDep2⟩
  have hk : k < A085794Cert.subChunkCount i := by have := Nat.le_of_ble_eq_true hkLt; rw [nat_add] at this; omega
  have hbEq2 : packWord u2 = A085794Cert.subChunkBits i k := (nat_beq_iff _ _).mp hBits2
  have hdEq2 : u2.length = A085794Cert.subChunkDepth i k := (nat_beq_iff _ _).mp hDep2
  have hChkOk := A085794Cert.subChunks_ok i hi k hk
  rw [← hbEq2, ← hdEq2] at hChkOk
  exact cert_checkTree_sound ext2 u2 (A085794Cert.subChunkTree i k) hu2 hChkOk hsf2 hle2 hfb2

/-- Complete kernel-checked certificate theorem for all valid fixing blocks starting with `[0, 1]` (`N = 40`). -/
theorem paperIII_cert_01_40 {x : List (Fin 3)}
    (h40 : x.length = 40)
    (h0 : x[0]'(by omega) = 0) (h1 : x[1]'(by omega) = 1)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1))) :
    PaperIIIFBProp40 x := by
  have hxEq : x = ([0, 1] : List (Fin 3)) ++ x.drop 2 := by
    cases x with
    | nil => simp at h40
    | cons a tl =>
      cases tl with
      | nil => simp at h40
      | cons b rest =>
        simp at h0 h1
        subst h0; subst h1; rfl
  have hsf : FinSquareFree x := finSquareFree_prefix hfb
  rw [hxEq] at hsf hfb ⊢
  refine cert_checkRoot_sound40 _ (fun i ext u hu hleaf hsf' h40' hfb' => ?_)
    (x.drop 2) [0, 1] A085794Cert.tree_root (by decide)
    A085794Cert.tree_root_ok hsf (by simp; omega) hfb
  rcases cond_true_eq_true hleaf with ⟨hiLt, hleaf⟩
  rcases cond_true_eq_true hleaf with ⟨hBits, hDep⟩
  have hi : i < 76 := by have := Nat.le_of_ble_eq_true hiLt; rw [nat_add] at this; omega
  have hbEq : packWord u = A085794Cert.root14Bits i := (nat_beq_iff _ _).mp hBits
  have hdEq : u.length = 14 := (nat_beq_iff _ _).mp hDep
  have hTopOk := A085794Cert.subTop_ok i hi
  rw [← hbEq, ← hdEq] at hTopOk
  refine cert_checkRoot_sound40 _ (fun k ext2 u2 hu2 hleaf2 hsf2 h402 hfb2 => ?_)
    ext u (A085794Cert.subTop i) hu hTopOk hsf' h40' hfb'
  rcases cond_true_eq_true hleaf2 with ⟨hkLt, hleaf2⟩
  rcases cond_true_eq_true hleaf2 with ⟨hBits2, hDep2⟩
  have hk : k < A085794Cert.subChunkCount i := by have := Nat.le_of_ble_eq_true hkLt; rw [nat_add] at this; omega
  have hbEq2 : packWord u2 = A085794Cert.subChunkBits i k := (nat_beq_iff _ _).mp hBits2
  have hdEq2 : u2.length = A085794Cert.subChunkDepth i k := (nat_beq_iff _ _).mp hDep2
  have hChkOk := A085794Cert.subChunks_ok i hi k hk
  rw [← hbEq2, ← hdEq2] at hChkOk
  exact cert_checkTree_sound40 ext2 u2 (A085794Cert.subChunkTree i k) hu2 hChkOk hsf2 h402 hfb2

/-! #### 15C. `S_3` Symmetry Invariance & Universal Paper III Certificate (`2 ≤ N ≤ 40`) -/

def symBijection (a b : Fin 3) (x : Fin 3) : Fin 3 :=
  if x == a then 0 else if x == b then 1 else 2

def symBijectionInv (a b : Fin 3) (y : Fin 3) : Fin 3 :=
  if y == 0 then a else if y == 1 then b else A085794Cert.other3 a b

theorem symBijection_left_inv {a b : Fin 3} (hne : a ≠ b) (x : Fin 3) :
    symBijectionInv a b (symBijection a b x) = x := by
  revert a b x hne; decide

theorem symBijection_right_inv {a b : Fin 3} (hne : a ≠ b) (y : Fin 3) :
    symBijection a b (symBijectionInv a b y) = y := by
  revert a b y hne; decide

theorem symBijection_inj {a b : Fin 3} (hne : a ≠ b) (x y : Fin 3)
    (h : symBijection a b x = symBijection a b y) : x = y := by
  have := congrArg (symBijectionInv a b) h
  rwa [symBijection_left_inv hne, symBijection_left_inv hne] at this

theorem perm_finSquareFree {σ : Fin 3 → Fin 3}
    (hinj : ∀ a b, σ a = σ b → a = b) {u : List (Fin 3)}
    (hsf : FinSquareFree u) : FinSquareFree (u.map σ) := by
  intro i p hp hle
  simp only [List.length_map] at hle
  rcases hsf i p hp hle with ⟨k, hk, hne⟩
  exact ⟨k, hk, fun hEq => hne (hinj _ _ (by simpa using hEq))⟩

theorem perm_extendableBy {σ : Fin 3 → Fin 3}
    (hinj : ∀ a b, σ a = σ b → a = b) (hsurj : ∀ y, ∃ x, σ x = y) :
    ∀ (d : Nat) (u : List (Fin 3)), ExtendableBy u d → ExtendableBy (u.map σ) d
  | 0, u, h => perm_finSquareFree hinj h
  | d + 1, u, h => by
    simp only [ExtendableBy] at h ⊢
    rcases h with h0 | h1 | h2
    · have hm := perm_extendableBy hinj hsurj d (u ++ [0]) h0
      simp only [List.map_append, List.map_cons, List.map_nil] at hm
      match hσ : σ 0 with
      | ⟨0, _⟩ => left; rwa [hσ] at hm
      | ⟨1, _⟩ => right; left; rwa [hσ] at hm
      | ⟨2, _⟩ => right; right; rwa [hσ] at hm
    · have hm := perm_extendableBy hinj hsurj d (u ++ [1]) h1
      simp only [List.map_append, List.map_cons, List.map_nil] at hm
      match hσ : σ 1 with
      | ⟨0, _⟩ => left; rwa [hσ] at hm
      | ⟨1, _⟩ => right; left; rwa [hσ] at hm
      | ⟨2, _⟩ => right; right; rwa [hσ] at hm
    · have hm := perm_extendableBy hinj hsurj d (u ++ [2]) h2
      simp only [List.map_append, List.map_cons, List.map_nil] at hm
      match hσ : σ 2 with
      | ⟨0, _⟩ => left; rwa [hσ] at hm
      | ⟨1, _⟩ => right; left; rwa [hσ] at hm
      | ⟨2, _⟩ => right; right; rwa [hσ] at hm

theorem perm_forcedToCF {σ τ : Fin 3 → Fin 3}
    (hστ : ∀ x, σ (τ x) = x) (hτσ : ∀ x, τ (σ x) = x)
    {u f : List (Fin 3)} (h : ForcedToCF (u.map σ) f) :
    ForcedToCF u (f.map τ) := by
  have hinjσ : ∀ a b, σ a = σ b → a = b := fun a b e => by
    have := congrArg τ e; rwa [hτσ, hτσ] at this
  have hinjτ : ∀ a b, τ a = τ b → a = b := fun a b e => by
    have := congrArg σ e; rwa [hστ, hστ] at this
  have hsurjσ : ∀ y, ∃ x, σ x = y := fun y => ⟨τ y, hστ y⟩
  have hsurjτ : ∀ y, ∃ x, τ x = y := fun y => ⟨σ y, hτσ y⟩
  have hmap_inv : (u.map σ).map τ = u := by
    rw [List.map_map]
    have : τ ∘ σ = id := funext hτσ
    simp [this]
  rcases h with ⟨hsf, hSib, b1, b2, hne, he1, he2⟩
  refine ⟨?_, ?_, τ b1, τ b2, fun e => hne (hinjτ _ _ e), ?_, ?_⟩
  · have := perm_finSquareFree hinjτ hsf
    simpa [List.map_append, hmap_inv] using this
  · intro t ht c hneC hext
    have hm := perm_extendableBy hinjσ hsurjσ 3 _ hext
    have htake : (f.map τ).take t = (f.take t).map τ := List.map_take.symm
    have hmapF : ((f.take t).map τ).map σ = f.take t := by
      rw [List.map_map]; have : σ ∘ τ = id := funext hστ; simp [this]
    simp only [List.map_append, List.map_cons, List.map_nil, htake, hmapF] at hm
    apply hSib t (by simp at ht; exact ht) (σ c)
    · intro heq; apply hneC; simp only [List.getElem_map]; rw [← heq, hτσ]
    · exact hm
  · have := perm_extendableBy hinjτ hsurjτ 13 _ he1
    simpa [List.map_append, List.map_cons, List.map_nil, hmap_inv] using this
  · have := perm_extendableBy hinjτ hsurjτ 13 _ he2
    simpa [List.map_append, List.map_cons, List.map_nil, hmap_inv] using this

private theorem x2_map_eq (σ : Fin 3 → Fin 3) (x : List (Fin 3)) :
    x.map σ ++ (x.map σ).take ((x.map σ).length - 1) = (x ++ x.take (x.length - 1)).map σ := by
  simp only [List.length_map, List.map_append, List.map_take]

private theorem x2_map_getElem (σ : Fin 3 → Fin 3) (x : List (Fin 3)) (k : Nat)
    (hk : k < (x ++ x.take (x.length - 1)).length) :
    (x.map σ ++ (x.map σ).take ((x.map σ).length - 1))[k]'(by rw [x2_map_eq, List.length_map]; exact hk) =
      σ ((x ++ x.take (x.length - 1))[k]'hk) := by
  have h1 : (x.map σ ++ (x.map σ).take ((x.map σ).length - 1))[k]'(by rw [x2_map_eq, List.length_map]; exact hk) =
      ((x ++ x.take (x.length - 1)).map σ)[k]'(by rw [List.length_map]; exact hk) := by
    congr 1; exact x2_map_eq σ x
  rw [h1, List.getElem_map]

/-- **Universal Paper III Finite Certificate (`2 ≤ N ≤ 39`, all alphabets mod `S_3`).** -/
theorem paperIII_universal_cert {x : List (Fin 3)}
    (hge : 2 ≤ x.length) (hle : x.length ≤ 39)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1))) :
    PaperIIIFBProp x := by
  have hsf : FinSquareFree x := finSquareFree_prefix hfb
  have hne01 : x[0]'(by omega) ≠ x[1]'(by omega) := by
    rcases hsf 0 1 (by omega) (by omega) with ⟨k, hk, hne⟩
    have hk0 : k = 0 := by omega
    subst hk0; simpa using hne
  let a := x[0]'(by omega)
  let b := x[1]'(by omega)
  let σ := symBijection a b
  let τ := symBijectionInv a b
  have hτσ : ∀ c, τ (σ c) = c := symBijection_left_inv hne01
  have hστ : ∀ c, σ (τ c) = c := symBijection_right_inv hne01
  have hinjσ : ∀ u v, σ u = σ v → u = v := symBijection_inj hne01
  have hinjτ : ∀ u v, τ u = τ v → u = v := fun u v e => by
    have := congrArg σ e; rwa [hστ, hστ] at this
  have hsurjσ : ∀ y, ∃ u, σ u = y := fun y => ⟨τ y, hστ y⟩
  have hsurjτ : ∀ u, ∃ y, τ y = u := fun u => ⟨σ u, hτσ u⟩
  have h0 : (x.map σ)[0]'(by simp; omega) = 0 := by simp [σ, symBijection, a]
  have h1 : (x.map σ)[1]'(by simp; omega) = 1 := by
    simp only [List.getElem_map, σ, symBijection]
    have : (b == a) = false := beq_false_of_ne hne01.symm
    simp [this, b]
  have hx2map := x2_map_eq σ x
  have hfb_map : FinSquareFree (x.map σ ++ (x.map σ).take ((x.map σ).length - 1)) := by
    rw [hx2map]; exact perm_finSquareFree hinjσ hfb
  have hP := paperIII_cert_01 (x := x.map σ) (by simp; omega) (by simp; omega) h0 h1 hfb_map
  unfold PaperIIIFBProp at hP ⊢
  rcases hP with ⟨k1, altK1, j1, f2, hk1_1, hk1_2, hL2, hneK1_lt, hneK1_eq, hextK1, hJ1, hAbove, hL1, h35, h41, hfc2, h34, hJ0⟩
  simp only [List.length_map] at hk1_2 hL2 hneK1_eq h35 h41
  have hmap_inv : ∀ l : List (Fin 3), (l.map σ).map τ = l := fun l => by
    rw [List.map_map]; have : τ ∘ σ = id := funext hτσ; simp [this]
  have htake_map : ∀ (k : Nat), (x.map σ ++ (x.map σ).take ((x.map σ).length - 1)).take k =
      ((x ++ x.take (x.length - 1)).take k).map σ := fun k => by
    rw [hx2map, ← List.map_take]
  have htake_inv : ∀ (k : Nat) (c : Fin 3),
      ((x.map σ ++ (x.map σ).take ((x.map σ).length - 1)).take k ++ [c]).map τ =
      (x ++ x.take (x.length - 1)).take k ++ [τ c] := fun k c => by
    rw [htake_map, List.map_append, hmap_inv, List.map_cons, List.map_nil]
  refine ⟨k1, τ altK1, j1, f2.map τ, hk1_1, hk1_2, hL2, ?_, ?_, ?_, ?_, ?_, by simpa using hL1, by simpa using h35, by simpa using h41, ?_, ?_, ?_⟩
  · intro hlt heq
    have hlt' : k1 < (x.map σ ++ (x.map σ).take ((x.map σ).length - 1)).length := by
      rw [hx2map, List.length_map]; exact hlt
    apply hneK1_lt hlt'
    rw [x2_map_getElem σ x k1 hlt, ← heq, hστ]
  · intro hEq hn heq
    apply hneK1_eq hEq hn
    have hget : (x.map σ)[x.length - 1]'(by rw [List.length_map]; exact hn) = σ (x[x.length - 1]'hn) :=
      List.getElem_map _
    rw [hget, ← heq, hστ]
  · have h := perm_extendableBy hinjτ hsurjτ 13 _ hextK1
    rwa [htake_inv] at h
  · rcases hJ1 with ⟨hj1_1, hj1_lt, hL6, altJ1, hj1_len, haltJ1_ne, hextJ1⟩
    simp only [List.length_map] at hL6
    have hj1_len' : j1 < (x ++ x.take (x.length - 1)).length := by
      rw [hx2map, List.length_map] at hj1_len; exact hj1_len
    refine ⟨hj1_1, hj1_lt, hL6, τ altJ1, hj1_len', ?_, ?_⟩
    · intro heq; apply haltJ1_ne
      rw [x2_map_getElem σ x j1 hj1_len', ← heq, hστ]
    · have h := perm_extendableBy hinjτ hsurjτ 13 _ hextJ1
      rwa [htake_inv] at h
  · intro p hpgt hple alt hp1 hnePrev hneAt hneEnd hsfAlt
    have hple' : p ≤ 2 * (x.map σ).length - 1 := by rw [List.length_map]; exact hple
    have hp1' : p - 1 < (x.map σ ++ (x.map σ).take ((x.map σ).length - 1)).length := by
      rw [hx2map, List.length_map]; exact hp1
    have hsfAlt' : FinSquareFree ((x.map σ ++ (x.map σ).take ((x.map σ).length - 1)).take p ++ [σ alt]) := by
      have h := perm_finSquareFree hinjσ hsfAlt
      rwa [List.map_append, List.map_cons, List.map_nil, ← htake_map] at h
    have hres := hAbove p hpgt hple' (σ alt) hp1'
      (by intro heq; apply hnePrev; apply hinjσ; rw [x2_map_getElem σ x (p - 1) hp1] at heq; exact heq)
      (by intro hlt heq
          have hlt' : p < (x ++ x.take (x.length - 1)).length := by rw [hx2map, List.length_map] at hlt; exact hlt
          apply hneAt hlt'; apply hinjσ; rw [x2_map_getElem σ x p hlt'] at heq; exact heq)
      (by intro hEq hn heq
          have hEq' : p = 2 * x.length - 1 := by rw [List.length_map] at hEq; exact hEq
          have hn' : x.length - 1 < x.length := by rw [List.length_map] at hn; exact hn
          apply hneEnd hEq' hn'; apply hinjσ
          have hget : (x.map σ)[(x.map σ).length - 1]'hn = σ (x[x.length - 1]'hn') := by
            have : (x.map σ)[(x.map σ).length - 1]'hn = (x.map σ)[x.length - 1]'(by rw [List.length_map]; exact hn') := by
              congr 1; exact congrArg (· - 1) (List.length_map σ)
            rw [this, List.getElem_map]
          rw [hget] at heq; exact heq)
      hsfAlt'
    refine ⟨hres.1, fun hext => hres.2 ?_⟩
    have h := perm_extendableBy hinjσ hsurjσ 3 _ hext
    rwa [List.map_append, List.map_cons, List.map_nil, ← htake_map] at h
  · have hEq2 : ((x ++ x.take (x.length - 1)).take k1 ++ [τ altK1]).map σ =
        (x.map σ ++ (x.map σ).take ((x.map σ).length - 1)).take k1 ++ [altK1] := by
      rw [List.map_append, List.map_cons, List.map_nil, hστ, ← htake_map]
    have hfc2' : ForcedToCF (((x ++ x.take (x.length - 1)).take k1 ++ [τ altK1]).map σ) f2 := by
      rw [hEq2]; exact hfc2
    exact perm_forcedToCF hστ hτσ hfc2'
  · intro hlt66 c hc
    have hcm := perm_extendableBy hinjσ hsurjσ 13 _ hc
    have hmapF2 : (f2.map τ).map σ = f2 := by
      rw [List.map_map]; have : σ ∘ τ = id := funext hστ; simp [this]
    have hEq3 : ((x ++ x.take (x.length - 1)).take k1 ++ [τ altK1] ++ f2.map τ ++ [c]).map σ =
        (x.map σ ++ (x.map σ).take ((x.map σ).length - 1)).take k1 ++ [altK1] ++ f2 ++ [σ c] := by
      rw [List.map_append, List.map_append, List.map_append, List.map_cons, List.map_nil,
          List.map_cons, List.map_nil, hστ, hmapF2, ← htake_map]
    have hcm' : ExtendableBy ((x.map σ ++ (x.map σ).take ((x.map σ).length - 1)).take k1 ++ [altK1] ++ f2 ++ [σ c]) 13 := by
      rw [← hEq3]; exact hcm
    rcases h34 (by rw [List.length_map]; exact hlt66) (σ c) hcm' with ⟨f3, hL3, hfc3⟩
    refine ⟨f3.map τ, by simpa using hL3, ?_⟩
    have hfc3' : ForcedToCF (((x ++ x.take (x.length - 1)).take k1 ++ [τ altK1] ++ f2.map τ ++ [c]).map σ) f3 := by
      rw [hEq3]; exact hfc3
    exact perm_forcedToCF hστ hτσ hfc3'
  · intro hlt66 hgt12
    rcases hJ0 (by rw [List.length_map]; exact hlt66) (by simpa using hgt12) with ⟨j0, altJ0, hj0_len, hj0_1, hj0_lt, hL5, haltJ0_ne, hextJ0⟩
    have hj0_len' : j0 < (x ++ x.take (x.length - 1)).length := by
      rw [hx2map, List.length_map] at hj0_len; exact hj0_len
    refine ⟨j0, τ altJ0, hj0_len', hj0_1, hj0_lt, by simpa using hL5, ?_, ?_⟩
    · intro heq; apply haltJ0_ne
      rw [x2_map_getElem σ x j0 hj0_len', ← heq, hστ]
    · have h := perm_extendableBy hinjτ hsurjτ 13 _ hextJ0
      rwa [htake_inv] at h

/-- **Universal Paper III Finite Certificate (`N = 40`, all alphabets mod `S_3`).** -/
theorem paperIII_universal_cert40 {x : List (Fin 3)}
    (h40 : x.length = 40)
    (hfb : FinSquareFree (x ++ x.take (x.length - 1))) :
    PaperIIIFBProp40 x := by
  have hsf : FinSquareFree x := finSquareFree_prefix hfb
  have hne01 : x[0]'(by omega) ≠ x[1]'(by omega) := by
    rcases hsf 0 1 (by omega) (by omega) with ⟨k, hk, hne⟩
    have hk0 : k = 0 := by omega
    subst hk0; simpa using hne
  let a := x[0]'(by omega)
  let b := x[1]'(by omega)
  let σ := symBijection a b
  let τ := symBijectionInv a b
  have hτσ : ∀ c, τ (σ c) = c := symBijection_left_inv hne01
  have hστ : ∀ c, σ (τ c) = c := symBijection_right_inv hne01
  have hinjσ : ∀ u v, σ u = σ v → u = v := symBijection_inj hne01
  have hinjτ : ∀ u v, τ u = τ v → u = v := fun u v e => by
    have := congrArg σ e; rwa [hστ, hστ] at this
  have hsurjτ : ∀ u, ∃ y, τ y = u := fun u => ⟨σ u, hτσ u⟩
  have h0 : (x.map σ)[0]'(by simp; omega) = 0 := by simp [σ, symBijection, a]
  have h1 : (x.map σ)[1]'(by simp; omega) = 1 := by
    simp only [List.getElem_map, σ, symBijection]
    have : (b == a) = false := beq_false_of_ne hne01.symm
    simp [this, b]
  have hx2map := x2_map_eq σ x
  have hfb_map : FinSquareFree (x.map σ ++ (x.map σ).take ((x.map σ).length - 1)) := by
    rw [hx2map]; exact perm_finSquareFree hinjσ hfb
  have hP := paperIII_cert_01_40 (x := x.map σ) (by simp; omega) h0 h1 hfb_map
  unfold PaperIIIFBProp40 at hP ⊢
  rcases hP with ⟨k1, altK1, hk1_1, hk1_2, hL2, hneK1_lt, hneK1_eq, hextK1⟩
  simp only [List.length_map] at hk1_2 hL2 hneK1_eq
  have hmap_inv : ∀ l : List (Fin 3), (l.map σ).map τ = l := fun l => by
    rw [List.map_map]; have : τ ∘ σ = id := funext hτσ; simp [this]
  have htake_inv : ∀ (k : Nat) (c : Fin 3),
      ((x.map σ ++ (x.map σ).take ((x.map σ).length - 1)).take k ++ [c]).map τ =
      (x ++ x.take (x.length - 1)).take k ++ [τ c] := fun k c => by
    rw [hx2map, ← List.map_take, List.map_append, hmap_inv, List.map_cons, List.map_nil]
  refine ⟨k1, τ altK1, hk1_1, hk1_2, hL2, ?_, ?_, ?_⟩
  · intro hlt heq
    have hlt' : k1 < (x.map σ ++ (x.map σ).take ((x.map σ).length - 1)).length := by
      rw [hx2map, List.length_map]; exact hlt
    apply hneK1_lt hlt'
    rw [x2_map_getElem σ x k1 hlt, ← heq, hστ]
  · intro hEq hn heq
    apply hneK1_eq hEq hn
    have hget : (x.map σ)[x.length - 1]'(by rw [List.length_map]; exact hn) = σ (x[x.length - 1]'hn) :=
      List.getElem_map _
    rw [hget, ← heq, hστ]
  · have h := perm_extendableBy hinjτ hsurjτ 13 _ hextK1
    rwa [htake_inv] at h

end A085794
