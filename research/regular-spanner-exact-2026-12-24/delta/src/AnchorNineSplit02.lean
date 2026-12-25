import AnchorNineSplitBase
open Finset
namespace ShapeReduction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor9Split02 : anchor9SubBatch {(3,5)} := by decide +kernel
#print axioms anchor9Split02
end ShapeReduction
