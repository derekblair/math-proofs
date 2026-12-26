import SixSubBatch
open Finset
namespace ShapeReduction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem sixR123 : rightRegFor {(0,1),(0,2),(0,3)}={{(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)},{(1,2),(1,5),(2,4),(3,4),(3,5),(4,5)},{(1,3),(1,4),(2,4),(2,5),(3,5),(4,5)},{(1,3),(1,5),(2,4),(2,5),(3,4),(4,5)},{(1,4),(1,5),(2,3),(2,4),(3,5),(4,5)},{(1,4),(1,5),(2,3),(2,5),(3,4),(4,5)},{(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)}} := by decide +kernel
#print axioms sixR123
end ShapeReduction
