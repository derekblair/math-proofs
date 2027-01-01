import Std
namespace Erdos151R40H7
theorem only_endpoints (H E : Int) (h : 7≤H)
    (L : 156+8*H≤24*E-7600) (U : 2*E≤660-H) :
    (H=7 ∨ H=8) ∧ E=326 := by omega
theorem high_lone_units (A Ah p : Int) (A0 : 0≤A) (H0 : 0≤Ah)
    (pmax : p≤2) (bound : A+Ah≤4*p-7) (hi : Ah≤A) :
    p=2 ∧ Ah=0 := by omega
theorem high_odd_units (A Ah q : Int) (hi : 2≤Ah) (hA : Ah≤A)
    (budget : A+Ah≤5) (t : 27+A=2*q) : A=3 ∧ Ah=2 := by omega
theorem last_red_count : (148 : Nat) + 22/3 + 3 + 1 < 161 := by decide
#print axioms only_endpoints
#print axioms high_lone_units
#print axioms high_odd_units
#print axioms last_red_count
end Erdos151R40H7
