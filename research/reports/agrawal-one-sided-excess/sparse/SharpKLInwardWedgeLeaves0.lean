import SharpKLInwardWedgeNumer

namespace SharpKL
set_option maxRecDepth 100000
set_option maxHeartbeats 0


def wedgeLeafBatch0 : List ℕ := [
  wedgePrefixNumer18 512 3072 98304 32 72 16384,
  wedgePrefixNumer18 512 3072 98304 72 160 16384,
  wedgePrefixNumer18 128 3456 24576 160 352 16384,
  wedgePrefixNumer18 128 3456 24576 352 768 16384,
  wedgePrefixNumer18 32 3840 6144 768 1088 16384
]
theorem wedgeLeafBatch0_ok : wedgeLeafBatch0.all (fun z => decide (25*z≤16*capScale18^3))=true := by
  decide +kernel

end SharpKL
