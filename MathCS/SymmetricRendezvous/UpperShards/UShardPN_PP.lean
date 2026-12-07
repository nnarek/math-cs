module

public import MathCS.SymmetricRendezvous.UpperCertData

/-!
# Kernel-Checked `L = 27` Upper-Bound Trie Shard `UShardPN_PP`
-/

set_option autoImplicit false
set_option maxRecDepth 100000

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem upper_PN_PP : evalTriePP 23 2 4 triePN.left triePN.left = (0, 0) := by decide +kernel
theorem upper_PN_NP : evalTriePP 23 4 4 triePN.right triePN.left = (0, 0) := by decide +kernel

end MathCS.SymmetricRendezvous
