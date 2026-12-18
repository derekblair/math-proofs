import Lean
namespace SixMarkTwoAnchor

theorem terminalBuckets (a b c : Nat) (h1 : a ≤ 12) (h2 : b ≤ 13) (h3 : c ≤ 15) :
    6*12+1-3 = 70 ∧ 14+4*11+12 = 70 ∧ 15+5*11 = 70 ∧
    a + 3*11 + 2*12 ≤ 70 ∧ b + 4*11 + 13 ≤ 70 ∧ c + 5*11 ≤ 70 := by omega

theorem noRemainder (r : Nat) :
    13*r + 9 ≤ 13*(3*r)/3 + 9 := by omega

theorem oneRemainder (r : Nat) :
    13*r + 11 ≤ 13*(3*r+1)/3 + 9 := by omega

theorem twoRemainder (r : Nat) :
    13*r + 12 ≤ 13*(3*r+2)/3 + 9 := by omega

theorem totalShaftBound (P T : Nat) (hP : P ≤ 70) (hT : T ≤ 17) :
    2*(18+13*P/3+9*T)+2 ≤ 950 := by omega

#print axioms SixMarkTwoAnchor.noRemainder
#print axioms SixMarkTwoAnchor.totalShaftBound
end SixMarkTwoAnchor
