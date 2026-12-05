import Lean
namespace NextTruePort
theorem even_delta_gap (p q : Int) :
    ((p+2)-(q+1))-((p+1)-(q+2))=2 := by omega
theorem odd_delta_gap (p q : Int) :
    ((q+2)-(p+1))-((q+1)-(p+2))=2 := by omega
theorem positive_blocks (x y : Int) (h : x-y=2) : y<x := by omega
#print axioms even_delta_gap
#print axioms odd_delta_gap
#print axioms positive_blocks
end NextTruePort
