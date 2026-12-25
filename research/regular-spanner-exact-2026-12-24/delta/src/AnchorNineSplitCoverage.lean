import AnchorNineSplitBase
open Finset
namespace ShapeReduction
def anchor9Roster : Finset (Finset (Fin 9 × Fin 9)) := {∅,{(3,4)},{(3,5)},{(3,4),(3,5)},{(3,6)},{(3,4),(3,6)},{(3,5),(3,6)},{(3,4),(3,5),(3,6)},{(3,7)},{(3,4),(3,7)},{(3,5),(3,7)},{(3,4),(3,5),(3,7)},{(3,6),(3,7)},{(3,4),(3,6),(3,7)},{(3,5),(3,6),(3,7)},{(3,4),(3,5),(3,6),(3,7)},{(3,8)},{(3,4),(3,8)},{(3,5),(3,8)},{(3,4),(3,5),(3,8)},{(3,6),(3,8)},{(3,4),(3,6),(3,8)},{(3,5),(3,6),(3,8)},{(3,4),(3,5),(3,6),(3,8)},{(3,7),(3,8)},{(3,4),(3,7),(3,8)},{(3,5),(3,7),(3,8)},{(3,4),(3,5),(3,7),(3,8)},{(3,6),(3,7),(3,8)},{(3,4),(3,6),(3,7),(3,8)},{(3,5),(3,6),(3,7),(3,8)}}
set_option maxRecDepth 100000 in
theorem anchor9SplitCoverage : ∀ W : anchor9Left.powerset, W.val.card ≤ 4 → W.val ∈ anchor9Roster := by decide +kernel
#print axioms anchor9SplitCoverage
end ShapeReduction
