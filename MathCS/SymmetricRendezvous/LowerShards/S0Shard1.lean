module

public import MathCS.SymmetricRendezvous.LowerCertData0

/-!
# Kernel-Checked `m = 8` Bellman `S₀` Shard 1 (`[17, 37)`, 2030 pairs)

Verifies all 2030 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `17 ≤ i < 37` and `i ≤ j < 128` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 8000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s0Shard1 : checkRangeGoS0 17 37 allRows0 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
