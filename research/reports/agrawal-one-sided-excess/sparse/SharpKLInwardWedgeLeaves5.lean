import SharpKLInwardWedgeNumer

namespace SharpKL
set_option maxRecDepth 100000
set_option maxHeartbeats 0


def wedgeLeafBatch5 : List ℕ := [
  wedgePrefixNumer18 1088 1664 4096 11776 16384 16384,
  wedgePrefixNumer18 832 1280 2048 11776 16384 16384,
  wedgePrefixNumer18 640 896 1024 7680 11776 16384,
  wedgePrefixNumer18 448 672 512 7680 9216 16384,
  wedgePrefixNumer18 448 672 512 9216 11776 16384
]
theorem wedgeLeafBatch5_ok : wedgeLeafBatch5.all (fun z => decide (25*z≤16*capScale18^3))=true := by
  decide +kernel

end SharpKL
