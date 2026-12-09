module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 9 (`[86, 99)`, 2132 pairs)

Verifies all 2132 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `86 ≤ i < 99` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard9 : checkRangeGoS1 86 99 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
