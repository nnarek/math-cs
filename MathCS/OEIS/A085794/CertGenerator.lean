/-
  OEIS A085794: Untrusted Fast Bit-Packed Certificate Generator & Kernel Proof Builder.
  Runs in `CommandElabM` at compile time. The Lean 4 kernel NEVER trusts this code:
  every emitted `*_ok` theorem is checked independently by the C++ kernel via `Eq.refl true`
  with zero `native_decide` and zero custom axioms.
-/

import Lean
import MathCS.OEIS.A085794.CertKernel

namespace A085794Cert

section CertGen

open Lean Elab Command Meta

private instance : Inhabited CertTree := ⟨.sq 1⟩

private def maskArr : Array Nat := Id.run do
  let mut a : Array Nat := #[0]
  for p in [1:60] do
    a := a.push ((1 <<< (2 * p)) - 1)
  return a

private def findSqFast (bits len : Nat) : Nat := Id.run do
  let maxP := len / 2
  let mut p := 1
  while p <= maxP do
    let m := maskArr[p]!
    if (bits &&& m) == ((bits >>> (2 * p)) &&& m) then
      return p
    p := p + 1
  return 0

private def findExtFast (bits len : Nat) : Nat → Option Nat
  | 0 => some 0
  | d + 1 =>
    let h := bits &&& 3
    let c1 := if h == 0 then 1 else 0
    let c2 := if h == 2 then 1 else 2
    let b1 := (bits <<< 2) ||| c1
    let l1 := len + 1
    if findSqFast b1 l1 == 0 then
      match findExtFast b1 l1 d with
      | some ext => some ((ext <<< 2) ||| (c1 + 1))
      | none =>
        let b2 := (bits <<< 2) ||| c2
        if findSqFast b2 l1 == 0 then
          match findExtFast b2 l1 d with
          | some ext => some ((ext <<< 2) ||| (c2 + 1))
          | none => none
        else none
    else
      let b2 := (bits <<< 2) ||| c2
      if findSqFast b2 l1 == 0 then
        match findExtFast b2 l1 d with
        | some ext => some ((ext <<< 2) ||| (c2 + 1))
        | none => none
      else none

private def hasExt13Fast (bits len : Nat) : Option Nat :=
  findExtFast bits len 13

private def buildNotExtCert (bits len : Nat) : Nat → Option NotExtCert
  | 0 =>
    let p := findSqFast bits len
    if p > 0 then some (.dead p) else none
  | d' + 1 =>
    let p := findSqFast bits len
    if p > 0 then some (.dead p)
    else
      let h := bits &&& 3
      let c1 := if h == 0 then 1 else 0
      let c2 := if h == 2 then 1 else 2
      match buildNotExtCert ((bits <<< 2) ||| c1) (len + 1) d' with
      | none => none
      | some t1 =>
        match buildNotExtCert ((bits <<< 2) ||| c2) (len + 1) d' with
        | none => none
        | some t2 => some (.br t1 t2)

private def checkFBSqFast (bits depth : Nat) : Nat × Nat := Id.run do
  let lenX2 := 2 * depth - 1
  let mut cur := bits
  let mut curLen := depth
  for i in [:depth - 1] do
    let c := (bits >>> (2 * (depth - 1 - i))) &&& 3
    cur := (cur <<< 2) ||| c
    curLen := curLen + 1
    let p := findSqFast cur curLen
    if p > 0 then
      return (lenX2 - curLen, p)
  return (0, 0)

private partial def runStage1Fast (bits len : Nat) :
    Except String (Nat × Nat × ForcedCert × Nat × Nat × Nat × Nat) := do
  let h := bits &&& 3
  let c1 := if h == 0 then 1 else 0
  let c2 := if h == 2 then 1 else 2
  let b1 := (bits <<< 2) ||| c1
  let b2 := (bits <<< 2) ||| c2
  let l1 := len + 1
  let e1 := if findSqFast b1 l1 == 0 then hasExt13Fast b1 l1 else none
  let e2 := if findSqFast b2 l1 == 0 then hasExt13Fast b2 l1 else none
  match e1, e2 with
  | some ex1, some ex2 => return (bits, len, .nil, c1, c2, ex1, ex2)
  | some _, none =>
    match buildNotExtCert b2 l1 3 with
    | none => throw "sib2 not dead within 3"
    | some sibCert =>
      let (bEnd, lEnd, rest, bc1, bc2, ex1, ex2) ← runStage1Fast b1 l1
      return (bEnd, lEnd, .cons c1 sibCert rest, bc1, bc2, ex1, ex2)
  | none, some _ =>
    match buildNotExtCert b1 l1 3 with
    | none => throw "sib1 not dead within 3"
    | some sibCert =>
      let (bEnd, lEnd, rest, bc1, bc2, ex1, ex2) ← runStage1Fast b2 l1
      return (bEnd, lEnd, .cons c2 sibCert rest, bc1, bc2, ex1, ex2)
  | none, none => throw "Stage 1 Case (iv)"

private def forbAtFast (bits x2Bits lenX2 pos : Nat) : Nat :=
  if pos == lenX2 then bits &&& 3
  else (x2Bits >>> (2 * (lenX2 - 1 - pos))) &&& 3

private def buildFBFast (bits depth : Nat) : Except String FBCheck := do
  let (dropEnd, sqP) := checkFBSqFast bits depth
  if sqP > 0 then return .no dropEnd sqP
  let lenX2 := 2 * depth - 1
  let x2Bits := (bits <<< (2 * (depth - 1))) ||| (bits >>> 2)
  let mut k1 : Nat := 0
  let mut extK1 : Nat := 0
  let mut bK1 : Nat := 0
  for off in [:lenX2] do
    let pos := lenX2 - off
    let forb := forbAtFast bits x2Bits lenX2 pos
    let pBits := x2Bits >>> (2 * (lenX2 - pos))
    let alt := 3 - (pBits &&& 3) - forb
    let sBits := (pBits <<< 2) ||| alt
    let sLen := pos + 1
    if findSqFast sBits sLen == 0 then
      match hasExt13Fast sBits sLen with
      | some ext => k1 := pos; extK1 := ext; bK1 := sBits; break
      | none => pure ()
  if k1 == 0 then throw s!"no k1 for depth={depth}"
  if depth == 40 then return .ok40 k1 extK1
  let mut j1 : Nat := 0; let mut extJ1 : Nat := 0
  let mut j0 : Nat := 0; let mut extJ0 : Nat := 0
  for off in [:k1 - 1] do
    let pos := k1 - 1 - off
    let forb := forbAtFast bits x2Bits lenX2 pos
    let pBits := x2Bits >>> (2 * (lenX2 - pos))
    let alt := 3 - (pBits &&& 3) - forb
    let sBits := (pBits <<< 2) ||| alt
    let sLen := pos + 1
    if findSqFast sBits sLen == 0 then
      match hasExt13Fast sBits sLen with
      | some ext =>
        if j1 == 0 then j1 := pos; extJ1 := ext
        else j0 := pos; extJ0 := ext; break
      | none => pure ()
  let mut abv : List NotExtCert := []
  for off in [:lenX2 - k1] do
    let pos := lenX2 - off
    let forb := forbAtFast bits x2Bits lenX2 pos
    let pBits := x2Bits >>> (2 * (lenX2 - pos))
    let alt := 3 - (pBits &&& 3) - forb
    let sBits := (pBits <<< 2) ||| alt
    let sLen := pos + 1
    match buildNotExtCert sBits sLen 3 with
    | none => throw s!"aboveK1 failed at pos={pos}"
    | some c => abv := c :: abv
  let (bJ2, j2, f2, c1, c2, e21, e22) ← runStage1Fast bK1 (k1 + 1)
  let L2 := lenX2 - k1
  let L6 := lenX2 - j1
  let need0 := (2 * depth - L6 < 66) && (j2 > 12)
  let j0Out := if need0 then j0 else 0
  let eJ0Out := if need0 then extJ0 else 0
  if 2 * depth - L2 >= 66 then
    return .okHi k1 j1 extJ1 abv f2 e21 e22 j0Out eJ0Out
  else
    let (_, _, f3, _, _, e31, e32) ← runStage1Fast ((bJ2 <<< 2) ||| c1) (j2 + 1)
    let (_, _, f4, _, _, e41, e42) ← runStage1Fast ((bJ2 <<< 2) ||| c2) (j2 + 1)
    return .okLo k1 j1 extJ1 abv f2 f3 e31 e32 f4 e41 e42 j0Out eJ0Out

partial def buildRootRec (bits depth stopDepth : Nat) (leaves : Array (Nat × Nat)) :
    Except String (CertRoot × Array (Nat × Nat)) := do
  if depth == stopDepth then
    let idx := leaves.size
    return (.sub idx, leaves.push (bits, depth))
  let fb ← buildFBFast bits depth
  let h := bits &&& 3
  let c1 := if h == 0 then 1 else 0
  let c2 := if h == 2 then 1 else 2
  let b1 := (bits <<< 2) ||| c1
  let p1 := findSqFast b1 (depth + 1)
  let (ch1, leaves1) ←
    if p1 > 0 then pure (.rsq p1, leaves)
    else buildRootRec b1 (depth + 1) stopDepth leaves
  let b2 := (bits <<< 2) ||| c2
  let p2 := findSqFast b2 (depth + 1)
  let (ch2, leaves2) ←
    if p2 > 0 then pure (.rsq p2, leaves1)
    else buildRootRec b2 (depth + 1) stopDepth leaves1
  return (.rnd fb ch1 ch2, leaves2)

partial def buildTreeRec (bits depth maxLen : Nat) : Except String CertTree := do
  let fb ← buildFBFast bits depth
  if depth == maxLen then return .lf fb
  let h := bits &&& 3
  let c1 := if h == 0 then 1 else 0
  let c2 := if h == 2 then 1 else 2
  let b1 := (bits <<< 2) ||| c1
  let p1 := findSqFast b1 (depth + 1)
  let ch1 ← if p1 > 0 then pure (.sq p1) else buildTreeRec b1 (depth + 1) maxLen
  let b2 := (bits <<< 2) ||| c2
  let p2 := findSqFast b2 (depth + 1)
  let ch2 ← if p2 > 0 then pure (.sq p2) else buildTreeRec b2 (depth + 1) maxLen
  return .nd fb ch1 ch2

partial def collectRoots14 (bits depth : Nat) (acc : Array Nat) : Array Nat :=
  if depth == 14 then acc.push bits
  else
    let h := bits &&& 3
    let c1 := if h == 0 then 1 else 0
    let c2 := if h == 2 then 1 else 2
    let b1 := (bits <<< 2) ||| c1
    let acc1 := if findSqFast b1 (depth + 1) == 0 then collectRoots14 b1 (depth + 1) acc else acc
    let b2 := (bits <<< 2) ||| c2
    if findSqFast b2 (depth + 1) == 0 then collectRoots14 b2 (depth + 1) acc1 else acc1

private def eNEDead : Expr := mkConst ``NotExtCert.dead
private def eNEBr : Expr := mkConst ``NotExtCert.br
private def eFCNil : Expr := mkConst ``ForcedCert.nil
private def eFCCons : Expr := mkConst ``ForcedCert.cons
private def eFBNo : Expr := mkConst ``FBCheck.no
private def eFBOk40 : Expr := mkConst ``FBCheck.ok40
private def eFBOkHi : Expr := mkConst ``FBCheck.okHi
private def eFBOkLo : Expr := mkConst ``FBCheck.okLo
private def eCertSq : Expr := mkConst ``CertTree.sq
private def eCertLf : Expr := mkConst ``CertTree.lf
private def eCertNd : Expr := mkConst ``CertTree.nd
private def eRootSq : Expr := mkConst ``CertRoot.rsq
private def eRootSub : Expr := mkConst ``CertRoot.sub
private def eRootNd : Expr := mkConst ``CertRoot.rnd

private def neToExpr : NotExtCert → Expr
  | .dead p => mkApp eNEDead (mkNatLit p)
  | .br t1 t2 => mkApp2 eNEBr (neToExpr t1) (neToExpr t2)

private def neListToExpr (xs : List NotExtCert) : Expr :=
  let ty := mkConst ``NotExtCert
  let nilE := mkApp (mkConst ``List.nil [Level.zero]) ty
  let consC := mkApp (mkConst ``List.cons [Level.zero]) ty
  xs.foldr (fun x acc => mkApp2 consC (neToExpr x) acc) nilE

private def fcToExpr : ForcedCert → Expr
  | .nil => eFCNil
  | .cons c s r => mkApp3 eFCCons (mkNatLit c) (neToExpr s) (fcToExpr r)

private def fbToExpr : FBCheck → Expr
  | .no d p => mkApp2 eFBNo (mkNatLit d) (mkNatLit p)
  | .ok40 k e => mkApp2 eFBOk40 (mkNatLit k) (mkNatLit e)
  | .okHi k1 j1 eJ1 abv f2 e21 e22 j0 eJ0 =>
    mkAppN eFBOkHi #[mkNatLit k1, mkNatLit j1, mkNatLit eJ1, neListToExpr abv,
      fcToExpr f2, mkNatLit e21, mkNatLit e22, mkNatLit j0, mkNatLit eJ0]
  | .okLo k1 j1 eJ1 abv f2 f3 e31 e32 f4 e41 e42 j0 eJ0 =>
    mkAppN eFBOkLo #[mkNatLit k1, mkNatLit j1, mkNatLit eJ1, neListToExpr abv,
      fcToExpr f2, fcToExpr f3, mkNatLit e31, mkNatLit e32, fcToExpr f4, mkNatLit e41, mkNatLit e42,
      mkNatLit j0, mkNatLit eJ0]

def treeToExpr : CertTree → Expr
  | .sq p => mkApp eCertSq (mkNatLit p)
  | .lf fb => mkApp eCertLf (fbToExpr fb)
  | .nd fb l r => mkApp3 eCertNd (fbToExpr fb) (treeToExpr l) (treeToExpr r)

def rootToExpr : CertRoot → Expr
  | .rsq p => mkApp eRootSq (mkNatLit p)
  | .sub idx => mkApp eRootSub (mkNatLit idx)
  | .rnd fb l r => mkApp3 eRootNd (fbToExpr fb) (rootToExpr l) (rootToExpr r)

/-- Build `fun k : Nat => Nat.casesOn k v_0 (fun k => Nat.casesOn k v_1 ... fallback)`
    so `f 0 ≡ v_0` and `f (k + 1) ≡ tail k` definitionally! -/
def mkNatTableExpr (retTy fallback : Expr) (vals : Array Expr) : Expr :=
  let rec go (i : Nat) : Expr :=
    if h : i < vals.size then
      let v := vals[i]
      let rest := go (i + 1)
      let motive := mkLambda `_ .default (mkConst ``Nat) retTy
      mkLambda `k .default (mkConst ``Nat) <|
        mkApp4 (mkConst ``Nat.casesOn [Level.succ Level.zero]) motive (mkBVar 0) v rest
    else
      mkLambda `_ .default (mkConst ``Nat) fallback
  termination_by vals.size - i
  go 0

/-- Build a proof of `∀ k, k < proofs.size → P k` using `nat_lt_succ_elim` / `nat_lt_zero_elim`,
    assuming `P` is a function `Nat → Prop` such that `proofs[i]` has type `P i`. -/
def mkFinRangeProof (P : Expr) (proofs : Array Expr) : Expr :=
  let rec go (i : Nat) (curP : Expr) : Expr :=
    if h : i < proofs.size then
      let rem := proofs.size - 1 - i
      let nextP := mkLambda `k .default (mkConst ``Nat) <|
        mkApp curP (mkApp (mkConst ``Nat.succ) (mkBVar 0))
      let restPf := go (i + 1) nextP
      mkApp4 (mkConst ``nat_lt_succ_elim) curP (mkNatLit rem) proofs[i] restPf
    else
      mkApp (mkConst ``nat_lt_zero_elim) curP
  termination_by proofs.size - i
  go 0 P

def addDefOnly (name : Name) (ty val : Expr) : MetaM Unit :=
  addDecl <| .defnDecl {
    name := name
    levelParams := []
    type := ty
    value := val
    hints := .regular 0
    safety := .safe
  }

def addKernelBoolEqTrue (name : Name) (lhs : Expr) : MetaM Unit := do
  let ty := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  addDecl <| .thmDecl {
    name := name
    levelParams := []
    type := ty
    value := pf
  }

/-- Build predicate `fun k b d => cond (Nat.ble (Nat.add k 1) M) (cond (Nat.beq b (bitsFn k)) (Nat.beq d (depthFn k)) false) false`. -/
def mkSubOkPred (countExpr bitsFn depthFn : Expr) : Expr :=
  let natTy := mkConst ``Nat
  mkLambda `k .default natTy <|
    mkLambda `b .default natTy <|
      mkLambda `d .default natTy <|
        let kVar := mkBVar 2
        let bVar := mkBVar 1
        let dVar := mkBVar 0
        let cLt := mkApp2 (mkConst ``Nat.ble) (mkApp2 (mkConst ``Nat.add) kVar (mkNatLit 1)) countExpr
        let cB := mkApp2 (mkConst ``Nat.beq) bVar (mkApp bitsFn kVar)
        let cD := mkApp2 (mkConst ``Nat.beq) dVar (mkApp depthFn kVar)
        let inner := mkApp4 (mkConst ``cond [Level.succ Level.zero]) (mkConst ``Bool) cB cD (mkConst ``Bool.false)
        mkApp4 (mkConst ``cond [Level.succ Level.zero]) (mkConst ``Bool) cLt inner (mkConst ``Bool.false)

/-- Emit chunked certificate definitions & kernel-checked theorems for one depth-14 subtree `rootIdx`. -/
def emitSubtree (rootIdx : Nat) (rootBits : Nat) (splitDepth : Nat := 21) : CommandElabM Unit := do
  let (topRoot, leaves) ← match buildRootRec rootBits 14 splitDepth #[] with
    | .ok res => pure res
    | .error msg => throwError s!"emitSubtree({rootIdx}) top failed: {msg}"
  -- Build all chunk CertTrees in parallel via Task.spawn!
  let chunkTasks := leaves.map fun (b, d) =>
    Task.spawn (prio := .default) fun _ => buildTreeRec b d 40
  let mut chunkTrees : Array CertTree := #[]
  for t in chunkTasks do
    match t.get with
    | .ok ct => chunkTrees := chunkTrees.push ct
    | .error msg => throwError s!"emitSubtree({rootIdx}) chunk failed: {msg}"

  let M := leaves.size
  let topName := Name.mkStr2 "A085794Cert" s!"top_{rootIdx}"
  let cntName := Name.mkStr2 "A085794Cert" s!"chunkCount_{rootIdx}"
  let bitsName := Name.mkStr2 "A085794Cert" s!"chunkBits_{rootIdx}"
  let depthName := Name.mkStr2 "A085794Cert" s!"chunkDepth_{rootIdx}"
  let treeName := Name.mkStr2 "A085794Cert" s!"chunkTree_{rootIdx}"
  let topOkName := Name.mkStr2 "A085794Cert" s!"top_{rootIdx}_ok"
  let chunksOkName := Name.mkStr2 "A085794Cert" s!"chunks_{rootIdx}_ok"

  liftTermElabM do
    addDefOnly topName (mkConst ``CertRoot) (rootToExpr topRoot)
    addDefOnly cntName (mkConst ``Nat) (mkNatLit M)
    let bitsArr := leaves.map fun (b, _) => mkNatLit b
    let depthArr := leaves.map fun (_, d) => mkNatLit d
    addDefOnly bitsName (mkForall `k .default (mkConst ``Nat) (mkConst ``Nat))
      (mkNatTableExpr (mkConst ``Nat) (mkNatLit 0) bitsArr)
    addDefOnly depthName (mkForall `k .default (mkConst ``Nat) (mkConst ``Nat))
      (mkNatTableExpr (mkConst ``Nat) (mkNatLit 0) depthArr)

    let mut chunkConsts : Array Expr := #[]
    let mut chunkOkConsts : Array Expr := #[]
    for k in [:M] do
      let cName := Name.mkStr2 "A085794Cert" s!"chunk_{rootIdx}_{k}"
      let cOkName := Name.mkStr2 "A085794Cert" s!"chunk_{rootIdx}_{k}_ok"
      addDefOnly cName (mkConst ``CertTree) (treeToExpr chunkTrees[k]!)
      let (bk, dk) := leaves[k]!
      let lhs := mkApp3 (mkConst ``checkTree) (mkNatLit bk) (mkNatLit dk) (mkConst cName)
      addKernelBoolEqTrue cOkName lhs
      chunkConsts := chunkConsts.push (mkConst cName)
      chunkOkConsts := chunkOkConsts.push (mkConst cOkName)

    addDefOnly treeName (mkForall `k .default (mkConst ``Nat) (mkConst ``CertTree))
      (mkNatTableExpr (mkConst ``CertTree) (mkApp eCertSq (mkNatLit 1)) chunkConsts)

    -- Top check: checkRoot pred (root14Bits rootIdx) 14 top_i = true
    let pred := mkSubOkPred (mkConst cntName) (mkConst bitsName) (mkConst depthName)
    let rootBitsExpr := mkApp (mkConst `A085794Cert.root14Bits) (mkNatLit rootIdx)
    let topLhs := mkApp4 (mkConst ``checkRoot) pred rootBitsExpr (mkNatLit 14) (mkConst topName)
    addKernelBoolEqTrue topOkName topLhs

    -- Combined chunks_i_ok : ∀ k, k < chunkCount_i → checkTree (chunkBits_i k) (chunkDepth_i k) (chunkTree_i k) = true
    let natTy := mkConst ``Nat
    let propFn := mkLambda `k .default natTy <|
      mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool)
        (mkApp3 (mkConst ``checkTree)
          (mkApp (mkConst bitsName) (mkBVar 0))
          (mkApp (mkConst depthName) (mkBVar 0))
          (mkApp (mkConst treeName) (mkBVar 0)))
        (mkConst ``Bool.true)
    let allTy := mkForall `k .default natTy <|
      mkForall `hk .default (mkApp2 (mkConst ``Nat.lt) (mkBVar 0) (mkConst cntName))
        (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool)
          (mkApp3 (mkConst ``checkTree)
            (mkApp (mkConst bitsName) (mkBVar 1))
            (mkApp (mkConst depthName) (mkBVar 1))
            (mkApp (mkConst treeName) (mkBVar 1)))
          (mkConst ``Bool.true))
    let pf := mkFinRangeProof propFn chunkOkConsts
    addDecl <| .thmDecl {
      name := chunksOkName
      levelParams := []
      type := allTy
      value := pf
    }

/-- Emit a bucket of depth-14 subtrees in one module. -/
def emitSubtreeBucket (rootIdxs : List Nat) (splitDepth : Nat := 21) : CommandElabM Unit := do
  let roots14 := collectRoots14 1 2 #[]
  if roots14.size != 76 then
    throwError s!"Expected 76 depth-14 roots, got {roots14.size}"
  for i in rootIdxs do
    emitSubtree i roots14[i]! splitDepth

end CertGen

end A085794Cert
