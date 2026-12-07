module

public import MathCS.SymmetricRendezvous.LowerCertData1

/-!
# Kernel-Checked `m = 8` Bellman `S₁` Shard 5 (`[43, 53)`, 2085 pairs)

Verifies all 2085 upper-triangular centrosymmetric Kronecker inequalities `(i, j)`
with `43 ≤ i < 53` and `i ≤ j < 256` via pure-kernel `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem lowerCert_s1Shard5 : checkRangeGoS1 43 53 allRows1 = true := by
  decide +kernel

end MathCS.SymmetricRendezvous
