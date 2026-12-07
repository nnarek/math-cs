module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 15 (`[192, 256)`, 2080 pairs)

Verifies all 2080 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `192 ≤ i < 256` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard15 : checkRangeGoS1 192 256 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
