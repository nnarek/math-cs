module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 8 (`[75, 86)`, 1936 pairs)

Verifies all 1936 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `75 ≤ i < 86` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard8 : checkRangeGoS1 75 86 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
