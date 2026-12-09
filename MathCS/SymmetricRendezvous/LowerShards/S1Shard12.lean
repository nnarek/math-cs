module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 12 (`[128, 145)`, 2040 pairs)

Verifies all 2040 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `128 ≤ i < 145` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard12 : checkRangeGoS1 128 145 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
