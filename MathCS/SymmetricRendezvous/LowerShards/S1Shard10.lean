module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 10 (`[99, 113)`, 2107 pairs)

Verifies all 2107 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `99 ≤ i < 113` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard10 : checkRangeGoS1 99 113 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
