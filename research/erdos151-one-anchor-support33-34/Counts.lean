import Std
namespace Erdos151OneAnchor
theorem support34_boundary (E H P : Int) (h : 8≤H)
    (edge : 2*E+H≤1166-7*25) (L : 17*25+7*H≤P)
    (U : P≤33*E-15794) : False := by omega
theorem support33_boundary (E H P : Int) (h : 11≤H)
    (edge : 2*E+H≤1166-7*24) (L : 17*24+7*H≤P)
    (U : P≤33*E-15794) : False := by omega
theorem r54_boundary (E H P : Int) (h : 10≤H)
    (edge : 2*E+H≤1188-7*19) (L : 618≤P) (U : P≤32*E-16092) :
    False := by omega
theorem r55_remaining_edges (E H P : Int) (h : 12≤H)
    (edge : 2*E+H≤1210-7*14) (L : 492≤P) (U : P≤35*E-18700) :
    E=549 ∨ E=550 := by omega
theorem r56_boundary (E H P : Int) (h : 14≤H)
    (edge : 2*E+H≤1232-7*10) (L : 376≤P) (U : P≤38*E-21504) :
    False := by omega
theorem edge_balance (hi low hits : Nat) (seymour : low≤hi)
    (min_hits : 2*hi≤hits) (max_hits : hits≤2*low) :
    hi=low ∧ hits=2*hi ∧ hits=2*low := by omega
theorem actual_wing_deficit (d l t h : Nat) (hl : l≤4) (dmax : d+t+1≤12)
    (cap : h + d + l = 15) : t≤h := by omega
#print axioms support34_boundary
#print axioms support33_boundary
#print axioms r54_boundary
#print axioms r55_remaining_edges
#print axioms r56_boundary
#print axioms edge_balance
#print axioms actual_wing_deficit
end Erdos151OneAnchor
