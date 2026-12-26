import SharpKLInwardWedgeNumer

namespace SharpKL
set_option maxRecDepth 100000
set_option maxHeartbeats 0


def wedgeLeafBatch3 : List ℕ := [
  wedgePrefixNumer18 320 512 512 3584 5376 16384,
  wedgePrefixNumer18 320 512 512 5376 7680 16384,
  wedgePrefixNumer18 256 336 256 5376 7680 16384,
  wedgePrefixNumer18 128 4992 24576 7680 9216 16384,
  wedgePrefixNumer18 832 2560 4096 7680 9216 16384
]
theorem wedgeLeafBatch3_ok : wedgeLeafBatch3.all (fun z => decide (25*z≤16*capScale18^3))=true := by
  decide +kernel

end SharpKL
