import Init.Omega

namespace SixCount

theorem target_caps :
    16 * 216 = (3456 : Nat) ∧ 16^4 = (65536 : Nat) ∧ 16 * 216^2 = (746496 : Nat) := by decide

theorem complete_caps :
    16 * 256 = (4096 : Nat) ∧ 3456 * 16 = (55296 : Nat) ∧
    65536 * 16 = (1048576 : Nat) ∧ 746496 * 16 = (11943936 : Nat) := by decide

theorem direct_list_caps :
    18 * 3 = (54 : Nat) ∧ 18 * 3^2 = (162 : Nat) ∧ 18 * 3^3 = (486 : Nat) := by decide

theorem alternating_cycles (k : Nat) (h : 2*k ≤ 9) :
    k≤4 ∧ 2^k≤16 := by
  have h' : k≤4 := by omega
  refine ⟨h', ?_⟩
  obtain hk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide

#print axioms target_caps
#print axioms complete_caps
#print axioms direct_list_caps
#print axioms alternating_cycles
end SixCount
