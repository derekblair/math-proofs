import Std.Tactic

namespace FiberMoment

theorem combineTwo (a b x y : Int) :
    (a+b)*(a*x*x+b*y*y) - (a*x+b*y)*(a*x+b*y) = a*b*(x-y)*(x-y) := by
  grind

theorem positiveNewWeight (a b theta oldPositive oldNegative : Int)
    (h1 : a - b - oldNegative ≥ theta)
    (h2 : -b + oldPositive < theta)
    (h3 : oldNegative ≥ 0) : a > oldPositive := by omega

theorem negativeNewWeight (a b theta oldPositive oldNegative : Int)
    (h1 : a - oldNegative ≥ theta)
    (h2 : -b + a + oldPositive < theta)
    (h3 : oldPositive ≥ 0) : b > oldNegative := by omega

theorem shiftedPairDifference (a b x : Int) :
    a*x - b*(x+1) + b*x - a*(x-1) = a-b := by grind

theorem thirdDifferenceQuadratic (a b c x : Int) :
    (a*x*x+b*x+c) - 3*(a*(x+1)*(x+1)+b*(x+1)+c)
      + 3*(a*(x+2)*(x+2)+b*(x+2)+c)
      - (a*(x+3)*(x+3)+b*(x+3)+c) = 0 := by grind

#print axioms combineTwo
#print axioms positiveNewWeight
#print axioms negativeNewWeight
#print axioms shiftedPairDifference
#print axioms thirdDifferenceQuadratic

end FiberMoment
