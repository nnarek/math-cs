import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees00" : command =>
  emitSubtreeBucket [74, 2, 73, 61] 21

generate_Subtrees00

end A085794Cert
