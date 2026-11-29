import Init.Omega
namespace Erdos151ResidualCounts

theorem r33Ranges (e m : Nat) (he : e ≤ 132) (hpair : 236 ≤ e+m)
    (hcap : 2*m ≤ 216) : 104 ≤ m ∧ m ≤ 108 := by omega

theorem r33Flip104 (e m t tri : Nat)
  (he : e ≤ 132) (hm : m=104) (hpair : 236 ≤ e+m) (ht : e=m+t)
  (htri : 3*tri ≤ 72) : e+m=236 ∧ tri+1≤t := by omega

theorem r33Flip105 (e m t tri : Nat)
  (he : e ≤ 132) (hm : m=105) (hpair : 236 ≤ e+m) (ht : e=m+t)
  (htri : 3*tri ≤ 66) : e+m≤237 ∧ tri+2≤t := by omega

theorem r33Flip106 (e m t tri : Nat)
  (he : e ≤ 132) (hm : m=106) (hpair : 236 ≤ e+m) (ht : e=m+t)
  (htri : 3*tri ≤ 60) :
  (e=132 ∧ tri+6≤t) ∨ (e=131 ∧ tri+2≤t) ∨ (e=130 ∧ tri+1≤t) := by omega

theorem latePairing (m t p : Nat)
  (hm : 107 ≤ m) (hcap : m ≤ 108) (he : m+t ≤ 132) (hp : 3*p ≤ t) :
  m+p < 118 := by omega

theorem r48Equality (e m k sumWeight : Nat)
  (he : e≤240) (hpair : 444≤e+m) (hk : 12≤k)
  (hw : 6*k≤sumWeight) (hcap : 2*m+sumWeight≤480) :
  e=240 ∧ m=204 ∧ k=12 ∧ sumWeight=72 := by omega

theorem degreeFive (k x combined : Nat)
  (hk : 13≤k) (hx : 5≤x) (hcap : combined+7*k+2*x≤56*22) :
  combined≤1131 := by omega

theorem highStar (l h : Nat) (hpos : h>0) (hsey : l≤h) :
  ¬ 3*h ≤ 2*l := by omega

theorem supportCut (support lost kept : Nat)
  (hs : support=lost+kept) (hl : lost≤31) (hr : kept≤11) :
  support≤42 := by omega

#print axioms r33Ranges
#print axioms r33Flip104
#print axioms r33Flip105
#print axioms r33Flip106
#print axioms latePairing
#print axioms r48Equality
#print axioms degreeFive
#print axioms highStar
#print axioms supportCut
end Erdos151ResidualCounts
