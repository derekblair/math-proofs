import SharpKLInwardWedgeNumer

namespace SharpKL
set_option maxRecDepth 100000
set_option maxHeartbeats 0


def wedgeLeafBatch2 : List ℕ := [
  wedgePrefixNumer18 128 4992 24576 3584 5376 16384,
  wedgePrefixNumer18 832 2560 4096 3584 5376 16384,
  wedgePrefixNumer18 128 4992 24576 5376 7680 16384,
  wedgePrefixNumer18 1664 2944 8192 5376 7680 16384,
  wedgePrefixNumer18 736 1280 2048 5376 7680 16384
]
theorem wedgeLeafBatch2_ok : wedgeLeafBatch2.all (fun z => decide (25*z≤16*capScale18^3))=true := by
  decide +kernel

end SharpKL
