import Lean
namespace WalshLowDegree
def sign (a : Bool) : Int := if a then -1 else 1
theorem secondDifference (a b : Bool) :
    sign a * sign b - sign a - sign b + 1 =
      if a && b then 4 else 0 := by
  cases a <;> cases b <;> decide
theorem thirdDifference (a b c : Bool) :
    sign a * sign b * sign c - sign a * sign b - sign a * sign c -
      sign b * sign c + sign a + sign b + sign c - 1 =
      if a && b && c then -8 else 0 := by
  cases a <;> cases b <;> cases c <;> decide
def difference (a : Bool) : Int := sign a - 1
def multDelta : List Bool → Int
  | [] => 1
  | a :: t => difference a * multDelta t
def negTwoPow : Nat → Int
  | 0 => 1
  | n+1 => (-2) * negTwoPow n
theorem multDelta_all (l : List Bool) :
    multDelta l = if l.all id then negTwoPow l.length else 0 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    cases a <;> simp [multDelta, difference, sign, ih, negTwoPow]
    split <;> simp_all
#print axioms secondDifference
#print axioms thirdDifference
#print axioms multDelta_all
end WalshLowDegree
