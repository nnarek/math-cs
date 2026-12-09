module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 13 (`[145, 165)`, 2030 pairs)

Verifies all 2030 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `145 ≤ i < 165` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard13 : checkRangeGoS1 145 165 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
