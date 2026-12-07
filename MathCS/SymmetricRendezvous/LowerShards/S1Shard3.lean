module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 3 (`[25, 34)`, 2043 pairs)

Verifies all 2043 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `25 ≤ i < 34` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard3 : checkRangeGoS1 25 34 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
