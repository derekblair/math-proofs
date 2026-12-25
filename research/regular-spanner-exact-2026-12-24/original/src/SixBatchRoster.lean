import SixBatch
open Finset
namespace ShapeReduction
theorem six_batch_roster : left6.powersetCard 3={{(0,1),(0,2),(0,3)},{(0,1),(0,2),(0,4)},{(0,1),(0,2),(0,5)},{(0,1),(0,3),(0,4)},{(0,1),(0,3),(0,5)},{(0,1),(0,4),(0,5)},{(0,2),(0,3),(0,4)},{(0,2),(0,3),(0,5)},{(0,2),(0,4),(0,5)},{(0,3),(0,4),(0,5)}} := by decide
#print axioms six_batch_roster
end ShapeReduction
