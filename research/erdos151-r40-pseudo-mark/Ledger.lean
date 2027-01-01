import Std
namespace Erdos151R40Pseudo
theorem high_endpoint_odd (e D : Int) (hD : D=1) (ledger : 2*e+D=360) : False := by omega
theorem endpoints (E m : Int) (lo : 325≤E) (hi : E≤326)
    (e : E≤179+m) (l : m≤148) :
    (E=325 ∧ (m=146 ∨ m=147 ∨ m=148)) ∨
    (E=326 ∧ (m=147 ∨ m=148)) := by omega
theorem impossible_325_148 (A C hz U : Int) (a : A=0) (u : U=0)
    (H : A+C+hz≤3) (hs : 60+A-C+3-hz+U=58) : False := by omega
theorem central_lone_equality (A C hz U : Int) (a : 0≤A) (b : C+hz≤1)
    (u : U=3-A+C+hz) (hi : 4≤U) : A=0 ∧ C+hz=1 := by omega
theorem at_least_four_edges_lost (dv dz loss : Int) (h : 5≤dv+dz)
    (h' : dv+dz≤loss+1) : 30-loss≤26 := by omega
#print axioms high_endpoint_odd
#print axioms endpoints
#print axioms impossible_325_148
#print axioms central_lone_equality
#print axioms at_least_four_edges_lost
end Erdos151R40Pseudo
