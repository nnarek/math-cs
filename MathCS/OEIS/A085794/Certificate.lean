import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots
import MathCS.OEIS.A085794.Subtrees00
import MathCS.OEIS.A085794.Subtrees01
import MathCS.OEIS.A085794.Subtrees02
import MathCS.OEIS.A085794.Subtrees03
import MathCS.OEIS.A085794.Subtrees04
import MathCS.OEIS.A085794.Subtrees05
import MathCS.OEIS.A085794.Subtrees06
import MathCS.OEIS.A085794.Subtrees07
import MathCS.OEIS.A085794.Subtrees08
import MathCS.OEIS.A085794.Subtrees09
import MathCS.OEIS.A085794.Subtrees10
import MathCS.OEIS.A085794.Subtrees11
import MathCS.OEIS.A085794.Subtrees12
import MathCS.OEIS.A085794.Subtrees13
import MathCS.OEIS.A085794.Subtrees14
import MathCS.OEIS.A085794.Subtrees15

namespace A085794Cert

open Lean Elab Command Meta

elab "assemble_certificate" : command => do
  let natTy := mkConst ``Nat
  let natToNat := mkForall `k .default natTy natTy
  let natToTree := mkForall `k .default natTy (mkConst ``CertTree)
  let fallbackTree := mkApp (mkConst ``CertTree.sq) (mkNatLit 1)
  let fallbackRoot := mkApp (mkConst ``CertRoot.rsq) (mkNatLit 1)

  let mut tops : Array Expr := #[]
  let mut cnts : Array Expr := #[]
  let mut bitsFns : Array Expr := #[]
  let mut depthFns : Array Expr := #[]
  let mut treeFns : Array Expr := #[]
  let mut topOks : Array Expr := #[]
  let mut chunksOks : Array Expr := #[]
  for i in [:76] do
    tops := tops.push (mkConst (Name.mkStr2 "A085794Cert" s!"top_{i}"))
    cnts := cnts.push (mkConst (Name.mkStr2 "A085794Cert" s!"chunkCount_{i}"))
    bitsFns := bitsFns.push (mkConst (Name.mkStr2 "A085794Cert" s!"chunkBits_{i}"))
    depthFns := depthFns.push (mkConst (Name.mkStr2 "A085794Cert" s!"chunkDepth_{i}"))
    treeFns := treeFns.push (mkConst (Name.mkStr2 "A085794Cert" s!"chunkTree_{i}"))
    topOks := topOks.push (mkConst (Name.mkStr2 "A085794Cert" s!"top_{i}_ok"))
    chunksOks := chunksOks.push (mkConst (Name.mkStr2 "A085794Cert" s!"chunks_{i}_ok"))

  liftTermElabM do
    addDefOnly `A085794Cert.subTop (mkForall `i .default natTy (mkConst ``CertRoot))
      (mkNatTableExpr (mkConst ``CertRoot) fallbackRoot tops)
    addDefOnly `A085794Cert.subChunkCount natToNat
      (mkNatTableExpr natTy (mkNatLit 0) cnts)
    addDefOnly `A085794Cert.subChunkBits (mkForall `i .default natTy natToNat)
      (mkNatTableExpr natToNat (mkLambda `_ .default natTy (mkNatLit 0)) bitsFns)
    addDefOnly `A085794Cert.subChunkDepth (mkForall `i .default natTy natToNat)
      (mkNatTableExpr natToNat (mkLambda `_ .default natTy (mkNatLit 0)) depthFns)
    addDefOnly `A085794Cert.subChunkTree (mkForall `i .default natTy natToTree)
      (mkNatTableExpr natToTree (mkLambda `_ .default natTy fallbackTree) treeFns)

    -- subTop_ok : ∀ i, i < 76 → checkRoot (subPred i) (root14Bits i) 14 (subTop i) = true
    let mkTopProp (iIdx : Nat) : Expr :=
      let pred := mkSubOkPred
        (mkApp (mkConst `A085794Cert.subChunkCount) (mkBVar (iIdx + 3)))
        (mkApp (mkConst `A085794Cert.subChunkBits) (mkBVar (iIdx + 3)))
        (mkApp (mkConst `A085794Cert.subChunkDepth) (mkBVar (iIdx + 3)))
      mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool)
        (mkApp4 (mkConst ``checkRoot) pred
          (mkApp (mkConst `A085794Cert.root14Bits) (mkBVar iIdx))
          (mkNatLit 14)
          (mkApp (mkConst `A085794Cert.subTop) (mkBVar iIdx)))
        (mkConst ``Bool.true)
    let topPropFn := mkLambda `i .default natTy (mkTopProp 0)
    let topAllTy := mkForall `i .default natTy <|
      mkForall `hi .default (mkApp2 (mkConst ``Nat.lt) (mkBVar 0) (mkNatLit 76))
        (mkTopProp 1)
    addDecl <| .thmDecl {
      name := `A085794Cert.subTop_ok
      levelParams := []
      type := topAllTy
      value := mkFinRangeProof topPropFn topOks
    }

    -- subChunks_ok : ∀ i, i < 76 → ∀ k, k < subChunkCount i → checkTree (subChunkBits i k) (subChunkDepth i k) (subChunkTree i k) = true
    let mkChunkProp (iIdx : Nat) : Expr :=
      mkForall `k .default natTy <|
        mkForall `hk .default (mkApp2 (mkConst ``Nat.lt) (mkBVar 0) (mkApp (mkConst `A085794Cert.subChunkCount) (mkBVar (iIdx + 1))))
          (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool)
            (mkApp3 (mkConst ``checkTree)
              (mkApp2 (mkConst `A085794Cert.subChunkBits) (mkBVar (iIdx + 2)) (mkBVar 1))
              (mkApp2 (mkConst `A085794Cert.subChunkDepth) (mkBVar (iIdx + 2)) (mkBVar 1))
              (mkApp2 (mkConst `A085794Cert.subChunkTree) (mkBVar (iIdx + 2)) (mkBVar 1)))
            (mkConst ``Bool.true))
    let chunkPropFn := mkLambda `i .default natTy (mkChunkProp 0)
    let chunkAllTy := mkForall `i .default natTy <|
      mkForall `hi .default (mkApp2 (mkConst ``Nat.lt) (mkBVar 0) (mkNatLit 76))
        (mkChunkProp 1)
    addDecl <| .thmDecl {
      name := `A085794Cert.subChunks_ok
      levelParams := []
      type := chunkAllTy
      value := mkFinRangeProof chunkPropFn chunksOks
    }

assemble_certificate

end A085794Cert
