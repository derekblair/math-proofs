/-
  `CutsD5_r10.lean`: Auto-generated `drat-trim` pruned `C6` residual cuts for `r0 = 10` (4 leaves).
-/

import CNFC6_D5

namespace Erdos149

private def cuts_n10_r10_r10light : List C6Tuple := []
private def cuts_n12_r10_r10light : List C6Tuple := []
private def cuts_n14_r10_r10light : List C6Tuple := []
private def cuts_n16_r10_r10light : List C6Tuple := []

def leavesD5_r10 : List LeafD5 := [
  { n := 10, r0 := 10, mode := LeafMode.r10Light, extraCuts := cuts_n10_r10_r10light },
  { n := 12, r0 := 10, mode := LeafMode.r10Light, extraCuts := cuts_n12_r10_r10light },
  { n := 14, r0 := 10, mode := LeafMode.r10Light, extraCuts := cuts_n14_r10_r10light },
  { n := 16, r0 := 10, mode := LeafMode.r10Light, extraCuts := cuts_n16_r10_r10light }
]

theorem leavesD5_r10_length : leavesD5_r10.length = 4 := rfl

end Erdos149
