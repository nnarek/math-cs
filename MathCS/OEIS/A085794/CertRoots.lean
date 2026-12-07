import Lean
import MathCS.OEIS.A085794.CertGenerator

namespace A085794Cert

open Lean Elab Command Meta

elab "generate_paperIII_root" : command => do
  let (rootVal, leaves) ← match buildRootRec 1 2 14 #[] with
    | .ok res => pure res
    | .error msg => throwError s!"generate_paperIII_root failed: {msg}"
  if leaves.size != 76 then
    throwError s!"Expected 76 depth-14 roots, got {leaves.size}"

  liftTermElabM do
    let bitsArr := leaves.map fun (b, _) => mkNatLit b
    addDefOnly `A085794Cert.root14Bits
      (mkForall `idx .default (mkConst ``Nat) (mkConst ``Nat))
      (mkNatTableExpr (mkConst ``Nat) (mkNatLit 0) bitsArr)
    addDefOnly `A085794Cert.tree_root
      (mkConst ``CertRoot)
      (rootToExpr rootVal)
    let depthFn := mkLambda `_ .default (mkConst ``Nat) (mkNatLit 14)
    let pred := mkSubOkPred (mkNatLit 76) (mkConst `A085794Cert.root14Bits) depthFn
    let lhs := mkApp4 (mkConst ``checkRoot) pred (mkNatLit 1) (mkNatLit 2) (mkConst `A085794Cert.tree_root)
    addKernelBoolEqTrue `A085794Cert.tree_root_ok lhs

generate_paperIII_root

end A085794Cert
