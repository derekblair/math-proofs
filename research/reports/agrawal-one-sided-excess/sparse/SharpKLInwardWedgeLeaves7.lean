import SharpKLInwardWedgeNumer

namespace SharpKL
set_option maxRecDepth 100000
set_option maxHeartbeats 0


def wedgeLeafBatch7 : List ℕ := [
  wedgePrefixNumer18 432 544 256 10240 11776 16384,
  wedgePrefixNumer18 336 400 256 11776 16384 16384,
  wedgePrefixNumer18 400 464 256 11776 16384 16384,
  wedgePrefixNumer18 464 544 256 11776 16384 16384,
  wedgePrefixNumer18 102 128 48 12800 16384 16384
]
theorem wedgeLeafBatch7_ok : wedgeLeafBatch7.all (fun z => decide (25*z≤16*capScale18^3))=true := by
  decide +kernel

end SharpKL
