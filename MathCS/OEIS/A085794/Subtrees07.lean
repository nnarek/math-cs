import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees07" : command =>
  emitSubtreeBucket [14, 6, 12, 65] 21

generate_Subtrees07

end A085794Cert
