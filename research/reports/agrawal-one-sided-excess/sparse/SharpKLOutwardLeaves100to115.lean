import SharpKLOutwardTerminalPilot

namespace SharpKL

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_100 : outwardIndexedOK 0 16 84 99 256 96 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_101 : outwardIndexedOK 16 24 70 84 64 24 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_102 : outwardIndexedOK 24 32 70 84 64 24 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_103 : outwardIndexedOK 16 24 84 99 64 24 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_104 : outwardIndexedOK 24 32 84 99 64 32 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_105 : outwardIndexedOK 0 16 99 114 128 48 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_106 : outwardIndexedOK 0 16 114 129 128 48 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_107 : outwardIndexedOK 16 24 99 129 256 128 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_108 : outwardIndexedOK 24 32 99 129 256 128 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_109 : outwardIndexedOK 0 8 129 158 64 32 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_110 : outwardIndexedOK 8 16 129 158 64 32 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_111 : outwardIndexedOK 0 16 158 187 128 64 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_112 : outwardIndexedOK 16 24 129 158 64 32 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_113 : outwardIndexedOK 24 32 129 158 128 64 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_114 : outwardIndexedOK 16 24 158 187 64 32 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_115 : outwardIndexedOK 24 32 158 187 64 40 := by
  unfold outwardIndexedOK
  decide +kernel

#print axioms outwardLeaf_115
end SharpKL
