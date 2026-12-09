module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 7 (`[64, 75)`, 2057 pairs)

Verifies all 2057 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `64 ≤ i < 75` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard7 : checkRangeGoS1 64 75 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
