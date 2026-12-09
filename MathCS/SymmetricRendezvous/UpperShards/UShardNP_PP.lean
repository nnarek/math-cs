module

public import MathCS.SymmetricRendezvous.UpperCertData

/-!
# Kernel-Checked `L = 27` Upper-Bound Trie Shard `UShardNP_PP`
-/

set_option autoImplicit false
set_option maxRecDepth 100000

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem upper_NP_PP : evalTriePP 23 2 4 trieNP.left trieNP.left = (0, 0) := by decide +kernel
theorem upper_NP_NP : evalTriePP 23 4 4 trieNP.right trieNP.left = (0, 0) := by decide +kernel

end MathCS.SymmetricRendezvous
