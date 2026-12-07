import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees04" : command =>
  emitSubtreeBucket [17, 10, 35, 1] 21

generate_Subtrees04

end A085794Cert
