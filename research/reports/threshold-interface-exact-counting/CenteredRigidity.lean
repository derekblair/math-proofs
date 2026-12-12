import Std
namespace CenteredRigidity
theorem grid_error : (24 : Nat)*100000 ≤ 2400000 := by decide
theorem rational_separation :
  (48 : Nat)*(3*50000+200) < 200*50000 := by decide
theorem sparse_arc (M : Nat) (h : 1000 ≤ M) :
  100*(M+5) ≤ 5*21*M := by omega
theorem populated_arc :
  (100 : Nat)*(6004*1000 + 15*50000) < 21*50000*1000 := by decide
theorem markov_exponent : (121 : Nat)^24 < 100^25 := by decide
theorem markov_slack : (8 : Nat)*100 < 7*128 := by decide
theorem tail_exponent : (24 : Nat)*50000^2 < 1000000000000 := by decide
theorem centered_matching (s t T : Int) : s+(T-t) ≥ T ↔ s≥t := by omega
#print axioms grid_error
#print axioms rational_separation
#print axioms sparse_arc
#print axioms populated_arc
#print axioms markov_exponent
#print axioms markov_slack
#print axioms tail_exponent
#print axioms centered_matching
end CenteredRigidity
