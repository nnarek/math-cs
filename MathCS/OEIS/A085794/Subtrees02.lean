import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees02" : command =>
  emitSubtreeBucket [49, 54, 46, 15, 40] 21

generate_Subtrees02

end A085794Cert
