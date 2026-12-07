module

public import MathCS.SymmetricRendezvous.UpperCertData

/-!
# Kernel-Checked `L = 27` Upper-Bound Trie Shard `UShardPN_NN`
-/

set_option autoImplicit false
set_option maxRecDepth 100000

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem upper_PN_NN : evalTriePP 23 2 4 triePN.right triePN.right = (564666510934001503749262, 80131530169515547432) := by decide +kernel

end MathCS.SymmetricRendezvous
