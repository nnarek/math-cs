/-
  OEIS A085794: Pure Kernel-Checked Bit-Packed Certificate Evaluators.
  Zero external imports (pure Lean 4 core), zero `native_decide`, zero custom axioms.
  Words are encoded in base 4 (2 bits per ternary letter, MSB = first letter, LSB = last letter),
  so suffix-square checks reduce to O(1) C++ kernel `Nat.mod`/`Nat.div`/`Nat.beq` primitives.
-/

namespace A085794Cert

def other3 (a b : Fin 3) : Fin 3 :=
  if a != 0 && b != 0 then 0
  else if a != 1 && b != 1 then 1
  else 2

def pow4 : Nat → Nat
  | 0 => 1
  | 1 => 4
  | 2 => 16
  | 3 => 64
  | 4 => 256
  | 5 => 1024
  | 6 => 4096
  | 7 => 16384
  | 8 => 65536
  | 9 => 262144
  | 10 => 1048576
  | 11 => 4194304
  | 12 => 16777216
  | 13 => 67108864
  | 14 => 268435456
  | 15 => 1073741824
  | 16 => 4294967296
  | 17 => 17179869184
  | 18 => 68719476736
  | 19 => 274877906944
  | 20 => 1099511627776
  | 21 => 4398046511104
  | 22 => 17592186044416
  | 23 => 70368744177664
  | 24 => 281474976710656
  | 25 => 1125899906842624
  | 26 => 4503599627370496
  | 27 => 18014398509481984
  | 28 => 72057594037927936
  | 29 => 288230376151711744
  | 30 => 1152921504606846976
  | 31 => 4611686018427387904
  | 32 => 18446744073709551616
  | 33 => 73786976294838206464
  | 34 => 295147905179352825856
  | 35 => 1180591620717411303424
  | 36 => 4722366482869645213696
  | 37 => 18889465931478580854784
  | 38 => 75557863725914323419136
  | 39 => 302231454903657293676544
  | 40 => 1208925819614629174706176
  | 41 => 4835703278458516698824704
  | 42 => 19342813113834066795298816
  | 43 => 77371252455336267181195264
  | 44 => 309485009821345068724781056
  | 45 => 1237940039285380274899124224
  | 46 => 4951760157141521099596496896
  | 47 => 19807040628566084398385987584
  | 48 => 79228162514264337593543950336
  | 49 => 316912650057057350374175801344
  | 50 => 1267650600228229401496703205376
  | n => Nat.pow 4 n

def hasSq (bits len p : Nat) : Bool :=
  cond (Nat.ble 1 p)
    (cond (Nat.ble (Nat.mul 2 p) len)
      (let m := pow4 p
       Nat.beq (Nat.mod bits m) (Nat.mod (Nat.div bits m) m))
      false)
    false

def noSqLoop (bits : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, m =>
    cond (Nat.beq (Nat.mod bits m) (Nat.mod (Nat.div bits m) m)) false
      (noSqLoop bits k (Nat.mul m 4))

def noSq8a (bits : Nat) : Bool :=
  cond (Nat.beq (Nat.mod bits 4) (Nat.mod (Nat.div bits 4) 4)) false <|
  cond (Nat.beq (Nat.mod bits 16) (Nat.mod (Nat.div bits 16) 16)) false <|
  cond (Nat.beq (Nat.mod bits 64) (Nat.mod (Nat.div bits 64) 64)) false <|
  cond (Nat.beq (Nat.mod bits 256) (Nat.mod (Nat.div bits 256) 256)) false <|
  cond (Nat.beq (Nat.mod bits 1024) (Nat.mod (Nat.div bits 1024) 1024)) false <|
  cond (Nat.beq (Nat.mod bits 4096) (Nat.mod (Nat.div bits 4096) 4096)) false <|
  cond (Nat.beq (Nat.mod bits 16384) (Nat.mod (Nat.div bits 16384) 16384)) false <|
  cond (Nat.beq (Nat.mod bits 65536) (Nat.mod (Nat.div bits 65536) 65536)) false true

def noSq8b (bits : Nat) : Bool :=
  cond (Nat.beq (Nat.mod bits 262144) (Nat.mod (Nat.div bits 262144) 262144)) false <|
  cond (Nat.beq (Nat.mod bits 1048576) (Nat.mod (Nat.div bits 1048576) 1048576)) false <|
  cond (Nat.beq (Nat.mod bits 4194304) (Nat.mod (Nat.div bits 4194304) 4194304)) false <|
  cond (Nat.beq (Nat.mod bits 16777216) (Nat.mod (Nat.div bits 16777216) 16777216)) false <|
  cond (Nat.beq (Nat.mod bits 67108864) (Nat.mod (Nat.div bits 67108864) 67108864)) false <|
  cond (Nat.beq (Nat.mod bits 268435456) (Nat.mod (Nat.div bits 268435456) 268435456)) false <|
  cond (Nat.beq (Nat.mod bits 1073741824) (Nat.mod (Nat.div bits 1073741824) 1073741824)) false <|
  cond (Nat.beq (Nat.mod bits 4294967296) (Nat.mod (Nat.div bits 4294967296) 4294967296)) false true

def noSq8c (bits : Nat) : Bool :=
  cond (Nat.beq (Nat.mod bits 17179869184) (Nat.mod (Nat.div bits 17179869184) 17179869184)) false <|
  cond (Nat.beq (Nat.mod bits 68719476736) (Nat.mod (Nat.div bits 68719476736) 68719476736)) false <|
  cond (Nat.beq (Nat.mod bits 274877906944) (Nat.mod (Nat.div bits 274877906944) 274877906944)) false <|
  cond (Nat.beq (Nat.mod bits 1099511627776) (Nat.mod (Nat.div bits 1099511627776) 1099511627776)) false <|
  cond (Nat.beq (Nat.mod bits 4398046511104) (Nat.mod (Nat.div bits 4398046511104) 4398046511104)) false <|
  cond (Nat.beq (Nat.mod bits 17592186044416) (Nat.mod (Nat.div bits 17592186044416) 17592186044416)) false <|
  cond (Nat.beq (Nat.mod bits 70368744177664) (Nat.mod (Nat.div bits 70368744177664) 70368744177664)) false <|
  cond (Nat.beq (Nat.mod bits 281474976710656) (Nat.mod (Nat.div bits 281474976710656) 281474976710656)) false true

def noSq8d (bits : Nat) : Bool :=
  cond (Nat.beq (Nat.mod bits 1125899906842624) (Nat.mod (Nat.div bits 1125899906842624) 1125899906842624)) false <|
  cond (Nat.beq (Nat.mod bits 4503599627370496) (Nat.mod (Nat.div bits 4503599627370496) 4503599627370496)) false <|
  cond (Nat.beq (Nat.mod bits 18014398509481984) (Nat.mod (Nat.div bits 18014398509481984) 18014398509481984)) false <|
  cond (Nat.beq (Nat.mod bits 72057594037927936) (Nat.mod (Nat.div bits 72057594037927936) 72057594037927936)) false <|
  cond (Nat.beq (Nat.mod bits 288230376151711744) (Nat.mod (Nat.div bits 288230376151711744) 288230376151711744)) false <|
  cond (Nat.beq (Nat.mod bits 1152921504606846976) (Nat.mod (Nat.div bits 1152921504606846976) 1152921504606846976)) false <|
  cond (Nat.beq (Nat.mod bits 4611686018427387904) (Nat.mod (Nat.div bits 4611686018427387904) 4611686018427387904)) false <|
  cond (Nat.beq (Nat.mod bits 18446744073709551616) (Nat.mod (Nat.div bits 18446744073709551616) 18446744073709551616)) false true

def noSq8e (bits : Nat) : Bool :=
  cond (Nat.beq (Nat.mod bits 73786976294838206464) (Nat.mod (Nat.div bits 73786976294838206464) 73786976294838206464)) false <|
  cond (Nat.beq (Nat.mod bits 295147905179352825856) (Nat.mod (Nat.div bits 295147905179352825856) 295147905179352825856)) false <|
  cond (Nat.beq (Nat.mod bits 1180591620717411303424) (Nat.mod (Nat.div bits 1180591620717411303424) 1180591620717411303424)) false <|
  cond (Nat.beq (Nat.mod bits 4722366482869645213696) (Nat.mod (Nat.div bits 4722366482869645213696) 4722366482869645213696)) false <|
  cond (Nat.beq (Nat.mod bits 18889465931478580854784) (Nat.mod (Nat.div bits 18889465931478580854784) 18889465931478580854784)) false <|
  cond (Nat.beq (Nat.mod bits 75557863725914323419136) (Nat.mod (Nat.div bits 75557863725914323419136) 75557863725914323419136)) false <|
  cond (Nat.beq (Nat.mod bits 302231454903657293676544) (Nat.mod (Nat.div bits 302231454903657293676544) 302231454903657293676544)) false <|
  cond (Nat.beq (Nat.mod bits 1208925819614629174706176) (Nat.mod (Nat.div bits 1208925819614629174706176) 1208925819614629174706176)) false true

def noSqFast (bits len : Nat) : Bool :=
  let maxP := Nat.div len 2
  cond (Nat.ble maxP 8) (noSqLoop bits maxP 4) <|
  cond (noSq8a bits)
    (cond (Nat.ble maxP 16) (noSqLoop bits (Nat.sub maxP 8) 262144) <|
     cond (noSq8b bits)
       (cond (Nat.ble maxP 24) (noSqLoop bits (Nat.sub maxP 16) 17179869184) <|
        cond (noSq8c bits)
          (cond (Nat.ble maxP 32) (noSqLoop bits (Nat.sub maxP 24) 1125899906842624) <|
           cond (noSq8d bits)
             (cond (Nat.ble maxP 40) (noSqLoop bits (Nat.sub maxP 32) 73786976294838206464) <|
              cond (noSq8e bits)
                (noSqLoop bits (Nat.sub maxP 40) 4835703278458516698824704)
                false)
             false)
          false)
       false)
    false

inductive NotExtCert where
  | dead (p : Nat)
  | br (c1 c2 : NotExtCert)

def checkNotExt (bits len : Nat) : Nat → NotExtCert → Bool
  | _, .dead p => hasSq bits len p
  | 0, .br _ _ => false
  | d + 1, .br t1 t2 =>
    let h := Nat.mod bits 4
    let c1 := match h with | 0 => 1 | _ => 0
    let c2 := match h with | 2 => 1 | _ => 2
    let l1 := Nat.add len 1
    cond (checkNotExt (Nat.add (Nat.mul bits 4) c1) l1 d t1)
         (checkNotExt (Nat.add (Nat.mul bits 4) c2) l1 d t2) false

inductive ForcedCert where
  | nil
  | cons (c : Nat) (sib : NotExtCert) (rest : ForcedCert)

def ForcedCert.toList : ForcedCert → List (Fin 3)
  | .nil => []
  | .cons c _ rest =>
    let f : Fin 3 := if c == 0 then ⟨0, by decide⟩ else if c == 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩
    f :: rest.toList

def checkForced (bits len : Nat) : ForcedCert → Option (Nat × Nat)
  | .nil => some (bits, len)
  | .cons c sib rest =>
    let h := Nat.mod bits 4
    let c1 := match h with | 0 => 1 | _ => 0
    let c2 := match h with | 2 => 1 | _ => 2
    let l1 := Nat.add len 1
    let sibC := cond (Nat.beq c c1) c2 c1
    cond (Nat.ble c 2)
      (cond (Nat.beq c h) none
        (cond (noSqFast (Nat.add (Nat.mul bits 4) c) l1)
          (cond (checkNotExt (Nat.add (Nat.mul bits 4) sibC) l1 3 sib)
            (checkForced (Nat.add (Nat.mul bits 4) c) l1 rest)
            none)
          none))
      none

def checkExt13Aux (bits len ext : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let d := Nat.mod ext 4
    cond (Nat.beq d 0) false <|
      let b2 := Nat.add (Nat.mul bits 4) (Nat.sub d 1)
      let l2 := Nat.add len 1
      cond (noSqFast b2 l2) (checkExt13Aux b2 l2 (Nat.div ext 4) k) false

def checkExt13 (bits len ext : Nat) : Bool :=
  checkExt13Aux bits len ext 13

def checkStage1Leaf (bits len : Nat) (fc : ForcedCert) (e1 e2 : Nat) : Option (Nat × Nat) :=
  match checkForced bits len fc with
  | none => none
  | some (bEnd, lEnd) =>
    let h := Nat.mod bEnd 4
    let c1 := match h with | 0 => 1 | _ => 0
    let c2 := match h with | 2 => 1 | _ => 2
    let b1 := Nat.add (Nat.mul bEnd 4) c1
    let b2 := Nat.add (Nat.mul bEnd 4) c2
    let l1 := Nat.add lEnd 1
    cond (noSqFast b1 l1)
      (cond (checkExt13 b1 l1 e1)
        (cond (noSqFast b2 l1)
          (cond (checkExt13 b2 l1 e2) (some (bEnd, lEnd)) none)
          none)
        none)
      none

def checkStage1Node (bits len : Nat) (fc : ForcedCert) : Option (Nat × Nat × Nat × Nat) :=
  match checkForced bits len fc with
  | none => none
  | some (bEnd, lEnd) =>
    let h := Nat.mod bEnd 4
    let c1 := match h with | 0 => 1 | _ => 0
    let c2 := match h with | 2 => 1 | _ => 2
    let b1 := Nat.add (Nat.mul bEnd 4) c1
    let b2 := Nat.add (Nat.mul bEnd 4) c2
    let l1 := Nat.add lEnd 1
    cond (noSqFast b1 l1)
      (cond (noSqFast b2 l1) (some (bEnd, lEnd, c1, c2)) none)
      none

def letterAt (bits len pos : Nat) : Nat :=
  Nat.mod (Nat.div bits (pow4 (Nat.sub (Nat.sub len 1) pos))) 4

def prefBits (bits len pos : Nat) : Nat :=
  Nat.div bits (pow4 (Nat.sub len pos))

def forbAtBit (bits x2Bits lenX2 pos : Nat) : Nat :=
  cond (Nat.beq pos lenX2) (Nat.mod bits 4) (letterAt x2Bits lenX2 pos)

def checkAltSq (x2Bits lenX2 pos forb : Nat) : Option (Nat × Nat) :=
  cond (Nat.ble 1 pos)
    (cond (Nat.ble pos lenX2)
      (let pBits := prefBits x2Bits lenX2 pos
       let prev := Nat.mod pBits 4
       let alt := Nat.sub 3 (Nat.add prev forb)
       let sBits := Nat.add (Nat.mul pBits 4) alt
       let sLen := Nat.add pos 1
       cond (noSqFast sBits sLen) (some (sBits, sLen)) none)
      none)
    none

def checkCFAt (x2Bits lenX2 pos forb extNat : Nat) : Bool :=
  match checkAltSq x2Bits lenX2 pos forb with
  | none => false
  | some (sBits, sLen) => checkExt13 sBits sLen extNat

def checkAboveK1 (bits x2Bits lenX2 j1 : Nat) : Nat → List NotExtCert → Bool
  | p, [] => Nat.ble (Nat.add lenX2 1) p
  | p, cert :: rest =>
    cond (Nat.ble p lenX2)
      (let forb := forbAtBit bits x2Bits lenX2 p
       let pBits := prefBits x2Bits lenX2 p
       let prev := Nat.mod pBits 4
       let alt := Nat.sub 3 (Nat.add prev forb)
       let sBits := Nat.add (Nat.mul pBits 4) alt
       let sLen := Nat.add p 1
       let okP :=
         match cert with
         | .dead sqp => hasSq sBits sLen sqp
         | .br _ _ =>
           cond (Nat.ble (Nat.sub p j1) 9) (checkNotExt sBits sLen 3 cert) false
       cond okP (checkAboveK1 bits x2Bits lenX2 j1 (Nat.add p 1) rest) false)
      false

inductive FBCheck where
  | no (dropEnd p : Nat)
  | ok40 (k1 eK1 : Nat)
  | okHi (k1 j1 eJ1 : Nat) (abv : List NotExtCert) (f2 : ForcedCert) (e21 e22 j0 eJ0 : Nat)
  | okLo (k1 j1 eJ1 : Nat) (abv : List NotExtCert)
         (f2 : ForcedCert) (f3 : ForcedCert) (e31 e32 : Nat)
         (f4 : ForcedCert) (e41 e42 : Nat) (j0 eJ0 : Nat)

def checkFB (bits depth : Nat) : FBCheck → Bool
  | .no dropEnd p =>
    let lenX2 := Nat.sub (Nat.mul 2 depth) 1
    let x2Bits := Nat.add (Nat.mul bits (pow4 (Nat.sub depth 1))) (Nat.div bits 4)
    hasSq (Nat.div x2Bits (pow4 dropEnd)) (Nat.sub lenX2 dropEnd) p
  | .ok40 k1 eK1 =>
    let lenX2 := Nat.sub (Nat.mul 2 depth) 1
    let x2Bits := Nat.add (Nat.mul bits (pow4 (Nat.sub depth 1))) (Nat.div bits 4)
    cond (Nat.beq depth 40)
      (cond (Nat.ble (Nat.sub lenX2 k1) 5)
        (checkCFAt x2Bits lenX2 k1 (forbAtBit bits x2Bits lenX2 k1) eK1)
        false)
      false
  | .okHi k1 j1 eJ1 abv f2 e21 e22 j0 eJ0 =>
    let lenX2 := Nat.sub (Nat.mul 2 depth) 1
    let x2Bits := Nat.add (Nat.mul bits (pow4 (Nat.sub depth 1))) (Nat.div bits 4)
    let L2 := Nat.sub lenX2 k1
    let L6 := Nat.sub lenX2 j1
    cond (Nat.ble L2 5)
      (cond (Nat.ble 66 (Nat.sub (Nat.mul 2 depth) L2))
        (cond (Nat.ble (Nat.add j1 1) k1)
          (cond (Nat.ble L6 11)
            (cond (checkCFAt x2Bits lenX2 j1 (forbAtBit bits x2Bits lenX2 j1) eJ1)
              (cond (checkAboveK1 bits x2Bits lenX2 j1 (Nat.add k1 1) abv)
                (match checkAltSq x2Bits lenX2 k1 (forbAtBit bits x2Bits lenX2 k1) with
                 | none => false
                 | some (bK1, lK1) =>
                   match checkStage1Leaf bK1 lK1 f2 e21 e22 with
                   | none => false
                   | some (_, j2) =>
                     let L1 := Nat.sub (Nat.sub j2 j1) 1
                     let ok35 := cond (Nat.ble depth 35) (cond (Nat.ble L1 8) (Nat.ble L6 8) false) true
                     cond (Nat.ble L1 11)
                       (cond ok35
                         (cond (Nat.ble 66 (Nat.sub (Nat.mul 2 depth) L6)) true
                           (cond (Nat.ble j2 12) true
                             (cond (Nat.ble 1 j0)
                               (cond (Nat.ble (Nat.add j0 1) j1)
                                 (cond (Nat.ble (Nat.sub (Nat.sub j2 j0) 1) 12)
                                   (checkCFAt x2Bits lenX2 j0 (forbAtBit bits x2Bits lenX2 j0) eJ0)
                                   false)
                                 false)
                               false)))
                         false)
                       false)
                false)
              false)
            false)
          false)
        false)
      false
  | .okLo k1 j1 eJ1 abv f2 f3 e31 e32 f4 e41 e42 j0 eJ0 =>
    let lenX2 := Nat.sub (Nat.mul 2 depth) 1
    let x2Bits := Nat.add (Nat.mul bits (pow4 (Nat.sub depth 1))) (Nat.div bits 4)
    let L2 := Nat.sub lenX2 k1
    let L6 := Nat.sub lenX2 j1
    cond (Nat.ble L2 5)
      (cond (Nat.ble (Nat.add j1 1) k1)
        (cond (Nat.ble L6 11)
          (cond (checkCFAt x2Bits lenX2 j1 (forbAtBit bits x2Bits lenX2 j1) eJ1)
            (cond (checkAboveK1 bits x2Bits lenX2 j1 (Nat.add k1 1) abv)
              (match checkAltSq x2Bits lenX2 k1 (forbAtBit bits x2Bits lenX2 k1) with
               | none => false
               | some (bK1, lK1) =>
                 match checkStage1Node bK1 lK1 f2 with
                 | none => false
                 | some (bJ2, j2, c1, c2) =>
                   let L1 := Nat.sub (Nat.sub j2 j1) 1
                   let okBounds :=
                     cond (Nat.ble L1 11)
                       (cond (cond (Nat.ble depth 35) (cond (Nat.ble L1 8) (Nat.ble L6 8) false) true)
                         (cond (Nat.ble (Nat.sub (Nat.mul 2 depth) L2) 41) (Nat.ble L1 7) true)
                         false)
                       false
                   cond okBounds
                     (match checkStage1Leaf (Nat.add (Nat.mul bJ2 4) c1) (Nat.add j2 1) f3 e31 e32 with
                      | none => false
                      | some (_, j3) =>
                        cond (Nat.ble (Nat.sub (Nat.sub j3 j1) 1) 12)
                          (match checkStage1Leaf (Nat.add (Nat.mul bJ2 4) c2) (Nat.add j2 1) f4 e41 e42 with
                           | none => false
                           | some (_, j4) =>
                             cond (Nat.ble (Nat.sub (Nat.sub j4 j1) 1) 12)
                               (cond (Nat.ble 66 (Nat.sub (Nat.mul 2 depth) L6)) true
                                 (cond (Nat.ble j2 12) true
                                   (cond (Nat.ble 1 j0)
                                     (cond (Nat.ble (Nat.add j0 1) j1)
                                       (cond (Nat.ble (Nat.sub (Nat.sub j2 j0) 1) 12)
                                         (checkCFAt x2Bits lenX2 j0 (forbAtBit bits x2Bits lenX2 j0) eJ0)
                                         false)
                                       false)
                                     false)))
                               false)
                          false)
                     false)
              false)
            false)
          false)
        false)
      false

inductive CertTree where
  | sq (p : Nat)
  | lf (fb : FBCheck)
  | nd (fb : FBCheck) (cA cB : CertTree)

def checkTree (bits depth : Nat) : CertTree → Bool
  | .sq p => hasSq bits depth p
  | .lf fb => cond (Nat.beq depth 40) (checkFB bits depth fb) false
  | .nd fb cA cB =>
    cond (checkFB bits depth fb)
      (let h := Nat.mod bits 4
       let c1 := match h with | 0 => 1 | _ => 0
       let c2 := match h with | 2 => 1 | _ => 2
       let d1 := Nat.add depth 1
       cond (checkTree (Nat.add (Nat.mul bits 4) c1) d1 cA)
            (checkTree (Nat.add (Nat.mul bits 4) c2) d1 cB)
            false)
      false

inductive CertRoot where
  | rsq (p : Nat)
  | sub (idx : Nat)
  | rnd (fb : FBCheck) (cA cB : CertRoot)

def checkRoot (subOk : Nat → Nat → Nat → Bool) (bits depth : Nat) : CertRoot → Bool
  | .rsq p => hasSq bits depth p
  | .sub idx => subOk idx bits depth
  | .rnd fb cA cB =>
    cond (checkFB bits depth fb)
      (let h := Nat.mod bits 4
       let c1 := match h with | 0 => 1 | _ => 0
       let c2 := match h with | 2 => 1 | _ => 2
       let d1 := Nat.add depth 1
       cond (checkRoot subOk (Nat.add (Nat.mul bits 4) c1) d1 cA)
            (checkRoot subOk (Nat.add (Nat.mul bits 4) c2) d1 cB)
            false)
      false

theorem nat_lt_zero_elim {P : Nat → Prop} : ∀ k, k < 0 → P k :=
  fun _ hk => absurd hk (Nat.not_lt_zero _)

theorem nat_lt_succ_elim {P : Nat → Prop} {n : Nat}
    (h0 : P 0) (hs : ∀ k, k < n → P (k + 1)) : ∀ k, k < n + 1 → P k
  | 0, _ => h0
  | k + 1, hk => hs k (Nat.lt_of_succ_lt_succ hk)

end A085794Cert
