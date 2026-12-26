import SharpKLOutwardTerminalPilot

namespace SharpKL

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_4 : outwardIndexedOK 0 8 15 17 32 20 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_5 : outwardIndexedOK 8 16 15 17 64 16 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_6 : outwardIndexedOK 0 8 17 18 32 8 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_7 : outwardIndexedOK 0 8 18 19 32 6 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_8 : outwardIndexedOK 8 16 17 18 32 8 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_9 : outwardIndexedOK 8 16 18 19 64 12 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_10 : outwardIndexedOK 16 24 15 17 64 16 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_11 : outwardIndexedOK 24 32 15 16 32 8 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_12 : outwardIndexedOK 24 32 16 17 32 8 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_13 : outwardIndexedOK 16 24 17 18 64 16 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_14 : outwardIndexedOK 16 24 18 19 64 16 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_15 : outwardIndexedOK 24 32 17 18 64 16 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_16 : outwardIndexedOK 24 32 18 19 64 16 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_17 : outwardIndexedOK 0 8 19 20 64 12 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_18 : outwardIndexedOK 0 8 20 21 128 24 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardLeaf_19 : outwardIndexedOK 0 8 21 22 128 24 := by
  unfold outwardIndexedOK
  decide +kernel

#print axioms outwardLeaf_19
end SharpKL
