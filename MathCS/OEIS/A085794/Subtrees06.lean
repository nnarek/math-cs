import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees06" : command =>
  emitSubtreeBucket [59, 26, 7, 9, 19] 21

generate_Subtrees06

end A085794Cert
