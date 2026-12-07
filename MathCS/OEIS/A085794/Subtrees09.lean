import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees09" : command =>
  emitSubtreeBucket [37, 57, 68, 38, 0] 21

generate_Subtrees09

end A085794Cert
