module

public import MathCS.SymmetricRendezvous.LowerCertData0

/-!
# Kernel-Checked `m = 8` Bellman `S₀` Shard 3 (`[64, 128)`, 2080 pairs)

Verifies all 2080 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `64 ≤ i < 128` and `i ≤ j < 128` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 8000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s0Shard3 : checkRangeGoS0 64 128 allRows0 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
