import Init.Omega
namespace Erdos151Order62
theorem r40Range (e m : Nat) (he : e≤180) (hlo : 322≤e+m)
    (hcap : 2*m≤290) : 142≤m ∧ m≤145 := by omega

theorem r40Flip (e m t tri : Nat) (he : e≤180) (hm : 142≤m ∧ m≤144)
    (hlo : 322≤e+m) (ht : e=m+t) (htri : 3*tri+7*m≤1099) :
    (e+m=322 ∧ tri+1≤t) ∨
    (e+m=323 ∧ tri+3≤t) ∨
    (e+m=324 ∧ tri+6≤t) := by omega

theorem r40Tight (e m t tri : Nat) (he : e≤180) (hm : m=145)
    (hlo : 322≤e+m) (ht : e=m+t) (htri : tri≤28)
    (htight : e=180 → tri≤26) :
    (e+m=322 ∧ tri+1≤t) ∨
    (e+m=323 ∧ tri+3≤t) ∨
    (e+m=324 ∧ tri+6≤t) ∨
    (e+m=325 ∧ tri+9≤t) := by omega

theorem r55Force (a d r combined pen : Nat)
    (hsize : a=d+r) (hsa : 25≤a) (hd : d≤7)
    (hlo : 1076≤combined) (hup : combined+7*r+pen≤1210) (hp : 4≤pen) :
    a=25 ∧ d=7 ∧ r=18 ∧ pen≤8 := by omega

theorem r55Mantel (dCross edgeIn degree : Nat)
    (hcut : dCross≤26) (hin : edgeIn≤15) (hdeg : degree=2*edgeIn+dCross)
    (hmin : degree≥56) :
    edgeIn=15 ∧ dCross=26 := by omega

theorem r47Pair (combined active protectedCount : Nat)
    (hlo : 836≤combined) (hhi : combined+6*active+protectedCount≤940)
    (ha : 17≤active) (hp : 4≤protectedCount) : False := by omega

theorem supportStar (support lost kept : Nat)
    (h : support=lost+kept) (hs : 36≤support) (hl : lost≤22) :
    14≤kept := by omega

#print axioms r40Range
#print axioms r40Flip
#print axioms r40Tight
#print axioms r55Force
#print axioms r55Mantel
#print axioms r47Pair
#print axioms supportStar
end Erdos151Order62
