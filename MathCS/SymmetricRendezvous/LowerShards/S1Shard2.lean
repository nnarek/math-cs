module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 2 (`[16, 25)`, 2124 pairs)

Verifies all 2124 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `16 ≤ i < 25` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard2 : checkRangeGoS1 16 25 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
