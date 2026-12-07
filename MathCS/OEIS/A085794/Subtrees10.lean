import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees10" : command =>
  emitSubtreeBucket [70, 21, 58, 4, 3] 21

generate_Subtrees10

end A085794Cert
