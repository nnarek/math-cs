import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees05" : command =>
  emitSubtreeBucket [50, 16, 66, 30, 27] 21

generate_Subtrees05

end A085794Cert
