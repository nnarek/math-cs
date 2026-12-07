module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 0 (`[0, 8)`, 2020 pairs)

Verifies all 2020 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `0 ≤ i < 8` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard0 : checkRangeGoS1 0 8 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
