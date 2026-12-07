import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees11" : command =>
  emitSubtreeBucket [13, 43, 51, 22] 21

generate_Subtrees11

end A085794Cert
