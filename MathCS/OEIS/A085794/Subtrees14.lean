import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees14" : command =>
  emitSubtreeBucket [45, 52, 29, 47] 21

generate_Subtrees14

end A085794Cert
