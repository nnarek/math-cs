import Lean
import MathCS.OEIS.A085794.CertGenerator
import MathCS.OEIS.A085794.CertRoots

namespace A085794Cert

open Lean Elab Command

elab "generate_Subtrees08" : command =>
  emitSubtreeBucket [69, 64, 23, 33, 32] 21

generate_Subtrees08

end A085794Cert
