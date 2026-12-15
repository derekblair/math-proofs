/-
  `CutsD5_r5.lean`: Auto-generated `drat-trim` pruned `C6` residual cuts for `r0 = 5` (7 leaves).
-/

import CNFC6_D5

namespace Erdos149

private def cuts_n7_r5_unsplit_t2a : List C6Tuple := []
private def cuts_n8_r5_unsplit_t2a : List C6Tuple := [
  (0, 2, 5, 3, 6, 4), (0, 2, 5, 4, 6, 3), (1, 2, 5, 3, 6, 4), (1, 2, 5, 3, 7, 4),
  (1, 2, 6, 3, 5, 4), (1, 2, 5, 4, 6, 3), (1, 3, 5, 2, 6, 4)
]
private def cuts_n9_r5_unsplit_t2a : List C6Tuple := [
  (1, 2, 5, 3, 6, 4), (1, 2, 5, 3, 7, 4), (1, 2, 7, 3, 5, 4), (1, 2, 5, 4, 7, 3),
  (2, 5, 3, 6, 4, 7), (2, 5, 4, 6, 3, 7), (2, 5, 3, 7, 4, 6), (2, 5, 4, 7, 3, 6)
]
private def cuts_n10_r5_unsplit_t2a : List C6Tuple := [
  (1, 2, 5, 3, 7, 4), (1, 2, 5, 4, 6, 3), (1, 2, 5, 4, 7, 3), (1, 2, 6, 4, 7, 3),
  (1, 3, 5, 2, 6, 4), (1, 3, 5, 2, 7, 4), (1, 3, 6, 2, 5, 4), (1, 3, 7, 2, 5, 4),
  (1, 3, 7, 2, 6, 4), (2, 5, 3, 6, 4, 7), (2, 5, 3, 7, 4, 6), (2, 6, 3, 5, 4, 7),
  (2, 6, 4, 5, 3, 7)
]
private def cuts_n11_r5_unsplit_t2a : List C6Tuple := []
private def cuts_n12_r5_unsplit_t2a : List C6Tuple := []
private def cuts_n13_r5_unsplit_t2a : List C6Tuple := []

def leavesD5_r5 : List LeafD5 := [
  { n := 7, r0 := 5, mode := LeafMode.unsplit true, extraCuts := cuts_n7_r5_unsplit_t2a },
  { n := 8, r0 := 5, mode := LeafMode.unsplit true, extraCuts := cuts_n8_r5_unsplit_t2a },
  { n := 9, r0 := 5, mode := LeafMode.unsplit true, extraCuts := cuts_n9_r5_unsplit_t2a },
  { n := 10, r0 := 5, mode := LeafMode.unsplit true, extraCuts := cuts_n10_r5_unsplit_t2a },
  { n := 11, r0 := 5, mode := LeafMode.unsplit true, extraCuts := cuts_n11_r5_unsplit_t2a },
  { n := 12, r0 := 5, mode := LeafMode.unsplit true, extraCuts := cuts_n12_r5_unsplit_t2a },
  { n := 13, r0 := 5, mode := LeafMode.unsplit true, extraCuts := cuts_n13_r5_unsplit_t2a }
]

theorem leavesD5_r5_length : leavesD5_r5.length = 7 := rfl

end Erdos149
