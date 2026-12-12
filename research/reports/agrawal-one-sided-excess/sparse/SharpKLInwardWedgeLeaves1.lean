import SharpKLInwardWedgeNumer

namespace SharpKL
set_option maxRecDepth 100000
set_option maxHeartbeats 0


def wedgeLeafBatch1 : List ℕ := [
  wedgePrefixNumer18 32 3840 6144 1088 1664 16384,
  wedgePrefixNumer18 128 4992 24576 1664 2432 16384,
  wedgePrefixNumer18 832 2560 4096 1664 2432 16384,
  wedgePrefixNumer18 128 4992 24576 2432 3584 16384,
  wedgePrefixNumer18 832 2560 4096 2432 3584 16384
]
theorem wedgeLeafBatch1_ok : wedgeLeafBatch1.all (fun z => decide (25*z≤16*capScale18^3))=true := by
  decide +kernel

end SharpKL
