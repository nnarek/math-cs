module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 11 (`[113, 128)`, 2040 pairs)

Verifies all 2040 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `113 ≤ i < 128` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard11 : checkRangeGoS1 113 128 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
