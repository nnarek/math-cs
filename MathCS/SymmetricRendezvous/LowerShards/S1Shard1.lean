module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 1 (`[8, 16)`, 1956 pairs)

Verifies all 1956 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `8 ≤ i < 16` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard1 : checkRangeGoS1 8 16 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
