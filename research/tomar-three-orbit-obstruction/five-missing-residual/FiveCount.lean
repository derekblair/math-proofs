import Init.Omega

namespace FiveCount

theorem first_exact_cover_rows : 9*2 = (18:Nat) := by decide
theorem optional_switches (n : Nat) (h : 2*n≤9) : n≤4 ∧ 2^n≤16 := by
  have h' : n≤4 := by omega
  refine ⟨h', ?_⟩
  obtain hh : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl <;> decide

theorem pencil_total_cap : 16*16 = (256:Nat) := by decide

#print axioms pencil_total_cap
#print axioms first_exact_cover_rows
#print axioms optional_switches
end FiveCount
