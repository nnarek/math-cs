module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 4 (`[34, 43)`, 1962 pairs)

Verifies all 1962 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `34 ≤ i < 43` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard4 : checkRangeGoS1 34 43 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
