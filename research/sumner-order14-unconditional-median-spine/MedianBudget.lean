import Mathlib.Tactic.IntervalCases
namespace MedianBudget

theorem seats (L distance consumed want reachable eligible : ℕ)
    (feedback : L + distance ≤ 2 * reachable)
    (subtractPath : reachable ≤ distance + eligible)
    (budget : 2*(consumed+want)+distance ≤ L+1) :
    consumed+want ≤ eligible := by omega

theorem exchange (before a b high low : ℕ) (order : low≤high) :
    2*(before+a)+high ≤ 2*(before+b+a)+high ∧
    2*(before+a+b)+low ≤ 2*(before+b+a)+high := by omega

#print axioms seats
#print axioms exchange
end MedianBudget
