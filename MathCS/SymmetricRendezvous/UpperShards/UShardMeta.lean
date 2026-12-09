module

public import MathCS.SymmetricRendezvous.UpperCertData

/-!
# Kernel-Checked `L = 27` Upper-Bound Trie Shard `UShardMeta`
-/

set_option autoImplicit false
set_option maxRecDepth 100000

@[expose] public section
set_option maxHeartbeats 12000000

namespace MathCS.SymmetricRendezvous

theorem upper_checkPN : checkBucket 11 entriesPN = true := by decide +kernel
theorem upper_checkNP : checkBucket 11 entriesNP = true := by decide +kernel
theorem upper_checkNN : checkBucket 12 entriesNN = true := by decide +kernel
theorem upper_wPN : triePN.weight = 233951146082 := by decide +kernel
theorem upper_wNP : trieNP.weight = 184646302710 := by decide +kernel
theorem upper_wNN : trieNN.weight = 581402551214 := by decide +kernel
theorem upper_wPN_l : triePN.left.weight = 0 := by decide +kernel
theorem upper_wPN_r : triePN.right.weight = 233951146082 := by decide +kernel
theorem upper_wNP_l : trieNP.left.weight = 0 := by decide +kernel
theorem upper_wNP_r : trieNP.right.weight = 184646302710 := by decide +kernel
theorem upper_wNN_l : trieNN.left.weight = 329347379177 := by decide +kernel
theorem upper_wNN_r : trieNN.right.weight = 252055172037 := by decide +kernel
theorem upper_mp : evalTrieMP 27 2 0 rootTrie rootTrie = (4248991332503475447792926, 0) := by decide +kernel
theorem upper_cross_NP_PN : evalTriePP 24 2 3 trieNP triePN = (308898512487338233262748, 0) := by decide +kernel
theorem upper_cross_NN_PN : evalTriePP 24 4 3 trieNN triePN = (804807391874488898271370, 0) := by decide +kernel
theorem upper_cross_NN_NP : evalTriePP 24 4 3 trieNN trieNP = (679575284555470716954570, 0) := by decide +kernel

end MathCS.SymmetricRendezvous
