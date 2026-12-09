module

public import MathCS.SymmetricRendezvous.LowerCertData0

/-!
# Kernel-Checked `m = 8` Bellman `S₀` Shard 2 (`[37, 64)`, 2106 pairs)

Verifies all 2106 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `37 ≤ i < 64` and `i ≤ j < 128` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 8000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s0Shard2 : checkRangeGoS0 37 64 allRows0 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
