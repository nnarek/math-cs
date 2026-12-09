module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 6 (`[53, 64)`, 2178 pairs)

Verifies all 2178 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `53 ≤ i < 64` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard6 : checkRangeGoS1 53 64 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
