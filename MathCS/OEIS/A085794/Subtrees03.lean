import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees03" : command =>
  emitSubtreeBucket [75, 60, 41, 5] 21

generate_Subtrees03

end A085794Cert
