import AnchorNineGenericBase
open Finset
namespace ShapeReduction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor9Split2221_15 : anchor9GenericSubBatch 2 2 2 5 {(3,4),(3,5),(3,6),(3,7)} := by decide +kernel
#print axioms anchor9Split2221_15
end ShapeReduction
