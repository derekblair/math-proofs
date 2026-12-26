import Init.Omega

namespace Erdos151TightStar

theorem initialLoneBound (e m : Nat)
    (hcap : e ≤ 94) (hcol : 170 ≤ e + m) :
    76 ≤ m := by omega

theorem pairingLoneBound (m p : Nat)
    (hcap : m + 3 * p ≤ 94) (hRamsey : 85 ≤ m + p) :
    81 ≤ m := by omega

theorem localLoneDegree (l a b c : Nat)
    (hcap : l + a + b + c ≤ 7)
    (ha : 4 ≤ l + a) (hb : 4 ≤ l + b) (hc : 4 ≤ l + c) :
    3 ≤ l := by omega

theorem activeCap (k m : Nat)
    (hm : 81 ≤ m) (hdeg : 2 * m + 4 * k ≤ 189) :
    k ≤ 6 := by omega

theorem noActiveStarBudget (b q1 q2 q3 : Nat)
    (hb : b ≤ 11) (h1 : q1 ≤ 4) (h2 : q2 ≤ 4) (h3 : q3 ≤ 4) :
    1 + b + q1 + q2 + q3 ≤ 24 := by omega

#print axioms initialLoneBound
#print axioms pairingLoneBound
#print axioms localLoneDegree
#print axioms activeCap
#print axioms noActiveStarBudget

end Erdos151TightStar
