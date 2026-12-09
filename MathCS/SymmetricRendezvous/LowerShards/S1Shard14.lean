module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 14 (`[165, 192)`, 2106 pairs)

Verifies all 2106 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `165 ≤ i < 192` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard14 : checkRangeGoS1 165 192 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
