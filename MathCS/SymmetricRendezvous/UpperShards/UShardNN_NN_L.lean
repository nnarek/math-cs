module

public import MathCS.SymmetricRendezvous.UpperCertData

/-!
# Kernel-Checked `L = 27` Upper-Bound Trie Shard `UShardNN_NN_L`
-/

set_option autoImplicit false
set_option maxRecDepth 100000

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem upper_NN_NN_PP : evalTriePP 22 2 5 trieNN.right.left trieNN.right.left = (602846124006071508284188, 88689032395221277614) := by decide +kernel
theorem upper_NN_NN_NP : evalTriePP 22 4 5 trieNN.right.right trieNN.right.left = (31052165615519001709085, 0) := by decide +kernel
theorem upper_NN_NN_wl : trieNN.right.left.weight = 239421679210 := by decide +kernel
theorem upper_NN_NN_wr : trieNN.right.right.weight = 12633492827 := by decide +kernel

end MathCS.SymmetricRendezvous
