module

public import MathCS.SymmetricRendezvous.UpperCertData

/-!
# Kernel-Checked `L = 27` Upper-Bound Trie Shard `UShardNN_NN_R`
-/

set_option autoImplicit false
set_option maxRecDepth 100000

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem upper_NN_NN_NN : evalTriePP 22 2 5 trieNN.right.right trieNN.right.right = (2484362277627482356810, 2572365554314912215) := by decide +kernel

end MathCS.SymmetricRendezvous
