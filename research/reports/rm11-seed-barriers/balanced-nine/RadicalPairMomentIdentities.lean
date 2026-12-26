import Lean

namespace RadicalPairMomentIdentities

def twist (h : Bool) (x : Int) : Int := if h then -x else x

theorem energy (h : Bool) (c d : Int) :
    (c+d)*(c+d) + twist h (c-d)*twist h (c-d) =
      2*(c*c+d*d) := by
  cases h <;>
    simp [twist, Int.neg_mul, Int.mul_neg, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.mul_comm d c] <;> omega

theorem signed_mass (h : Bool) (s c d : Int) :
    s*(c+d) + twist h s * twist h (c-d) = 2*(s*c) := by
  cases h <;> simp [twist, Int.neg_mul, Int.mul_neg, Int.mul_add, Int.mul_sub] <;> omega

theorem centered_cross (h : Bool) (a b c d : Int) :
    a*(c+d) + b*twist h (c-d) =
      (a+twist h b)*c+(a-twist h b)*d := by
  cases h <;>
    simp [twist, Int.neg_mul, Int.mul_neg, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] <;> omega

end RadicalPairMomentIdentities

#print axioms RadicalPairMomentIdentities.energy
#print axioms RadicalPairMomentIdentities.signed_mass
#print axioms RadicalPairMomentIdentities.centered_cross
