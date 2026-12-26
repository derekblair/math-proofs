import AnchorNineGenericBase
open Finset
namespace ShapeReduction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor9Split1321_07 : anchor9GenericSubBatch 1 3 2 5 {(3,4),(3,5),(3,6)} := by decide +kernel
#print axioms anchor9Split1321_07
end ShapeReduction
