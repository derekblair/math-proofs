import SharpKLInwardWedgeNumer

namespace SharpKL
set_option maxRecDepth 100000
set_option maxHeartbeats 0


def wedgeLeafBatch4 : List ℕ := [
  wedgePrefixNumer18 128 4992 24576 9216 11776 16384,
  wedgePrefixNumer18 1664 2944 8192 9216 11776 16384,
  wedgePrefixNumer18 736 1280 2048 9216 11776 16384,
  wedgePrefixNumer18 1024 4608 196608 11776 16384 16384,
  wedgePrefixNumer18 1536 17408 65536 11776 16384 16384
]
theorem wedgeLeafBatch4_ok : wedgeLeafBatch4.all (fun z => decide (25*z≤16*capScale18^3))=true := by
  decide +kernel

end SharpKL
