import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees01" : command =>
  emitSubtreeBucket [62, 36, 48, 31, 20, 11, 34, 71] 21

generate_Subtrees01

end A085794Cert
