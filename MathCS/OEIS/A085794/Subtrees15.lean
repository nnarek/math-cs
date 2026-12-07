import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees15" : command =>
  emitSubtreeBucket [28, 55, 44, 8] 21

generate_Subtrees15

end A085794Cert
