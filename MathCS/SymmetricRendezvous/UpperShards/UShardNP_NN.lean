module

public import MathCS.SymmetricRendezvous.UpperCertData

/-!
# Kernel-Checked `L = 27` Upper-Bound Trie Shard `UShardNP_NN`
-/

set_option autoImplicit false
set_option maxRecDepth 100000

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem upper_NP_NN : evalTriePP 23 2 4 trieNP.right trieNP.right = (323040040912374311646009, 40375560947698552635) := by decide +kernel

end MathCS.SymmetricRendezvous
