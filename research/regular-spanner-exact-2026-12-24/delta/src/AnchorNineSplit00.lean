import AnchorNineSplitBase
open Finset
namespace ShapeReduction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor9Split00 : anchor9SubBatch ∅ := by decide +kernel
#print axioms anchor9Split00
end ShapeReduction
