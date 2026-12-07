import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees13" : command =>
  emitSubtreeBucket [42, 67, 72, 24, 25] 21

generate_Subtrees13

end A085794Cert
