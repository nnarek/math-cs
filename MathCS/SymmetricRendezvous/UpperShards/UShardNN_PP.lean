module

public import MathCS.SymmetricRendezvous.UpperCertData

/-!
# Kernel-Checked `L = 27` Upper-Bound Trie Shard `UShardNN_PP`
-/

set_option autoImplicit false
set_option maxRecDepth 100000

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem upper_NN_PP : evalTriePP 23 2 4 trieNN.left trieNN.left = (914646640497714643135273, 87465240754587582846) := by decide +kernel
theorem upper_NN_NP : evalTriePP 23 4 4 trieNN.right trieNN.left = (620045928785026685023385, 0) := by decide +kernel

end MathCS.SymmetricRendezvous
