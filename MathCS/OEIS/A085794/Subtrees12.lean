import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees12" : command =>
  emitSubtreeBucket [63, 53, 56, 39, 18] 21

generate_Subtrees12

end A085794Cert
