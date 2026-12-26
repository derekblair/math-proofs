import SharpKLInwardWedgeNumer

namespace SharpKL
set_option maxRecDepth 100000
set_option maxHeartbeats 0


def wedgeLeafBatch6 : List ℕ := [
  wedgePrefixNumer18 640 832 1024 11776 16384 16384,
  wedgePrefixNumer18 416 512 512 11776 16384 16384,
  wedgePrefixNumer18 256 336 256 11776 16384 16384,
  wedgePrefixNumer18 336 432 256 7680 9216 16384,
  wedgePrefixNumer18 336 432 256 9216 11776 16384
]
theorem wedgeLeafBatch6_ok : wedgeLeafBatch6.all (fun z => decide (25*z≤16*capScale18^3))=true := by
  decide +kernel

end SharpKL
