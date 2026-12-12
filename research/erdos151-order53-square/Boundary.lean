import Init.Omega
namespace Erdos151Boundary
theorem squareBudget (s inter common d : Nat)
    (hcap : s ≤ 32) (hlow : 12 ≤ inter) (hc : common ≤ 1)
    (hcover : d + inter ≤ s + common + 4) : d ≤ 25 := by omega
theorem residualBounds (e m nonlone t degSum : Nat)
    (hcap : e ≤ 94) (hRamsey : 170 ≤ e+m) (hnl : e=m+nonlone)
    (hs : degSum=2*m) (ht : degSum+4*t≤189) :
    m≥76 ∧ nonlone≤18 ∧ t≤9 := by omega
#print axioms squareBudget
#print axioms residualBounds
end Erdos151Boundary
