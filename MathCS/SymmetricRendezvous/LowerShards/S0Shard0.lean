module

public import MathCS.SymmetricRendezvous.LowerCertData0

/-!
# Kernel-Checked `m = 8` Bellman `S₀` Shard 0 (`[0, 17)`, 2040 pairs)

Verifies all 2040 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `0 ≤ i < 17` and `i ≤ j < 128` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 8000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s0Shard0 : checkRangeGoS0 0 17 allRows0 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
