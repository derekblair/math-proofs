import Init

namespace MathProofs.Research.FourierScore

def character (x : Bool) : Int := if x then -1 else 1

theorem character_xor (x y : Bool) :
    character (Bool.xor x y) = character x * character y := by
  cases x <;> cases y <;> decide

theorem exact_filter (x y : Bool) (z : Int) :
    z - character x * character y * z = if Bool.xor x y then z + z else 0 := by
  cases x <;> cases y <;> simp [character] <;> omega

#print axioms character_xor
#print axioms exact_filter

end MathProofs.Research.FourierScore
