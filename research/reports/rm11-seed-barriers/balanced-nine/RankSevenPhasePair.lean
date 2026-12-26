import Lean

namespace BalancedNine.PhasePair

def badd (a b : Bool) : Bool := if a then !b else b

def norm (pivot value : Bool) : Bool := badd pivot value

theorem norm_pair (a b c d : Bool) :
    norm (badd a c) (badd b d) = badd (norm a b) (norm c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem pair_lookup (x y z t p : Bool) :
    badd (badd x y) (badd z t) = p ↔ badd x y = badd (badd z t) p := by
  cases x <;> cases y <;> cases z <;> cases t <;> cases p <;> decide

theorem norm_complement (p x : Bool) : norm (!p) (!x) = norm p x := by
  cases p <;> cases x <;> decide

theorem normalized_zero_iff (p x : Bool) : norm p x = false ↔ x = p := by
  cases p <;> cases x <;> decide

#print axioms norm_pair
#print axioms pair_lookup
#print axioms norm_complement
#print axioms normalized_zero_iff

end BalancedNine.PhasePair
