import Q8Part30
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block30 (s : ℕ) (hlo : 480 ≤ s) (hhi : s < 496) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert480, q8Check480⟩
  · exact ⟨q8Cert481, q8Check481⟩
  · exact ⟨q8Cert482, q8Check482⟩
  · exact ⟨q8Cert483, q8Check483⟩
  · exact ⟨q8Cert484, q8Check484⟩
  · exact ⟨q8Cert485, q8Check485⟩
  · exact ⟨q8Cert486, q8Check486⟩
  · exact ⟨q8Cert487, q8Check487⟩
  · exact ⟨q8Cert488, q8Check488⟩
  · exact ⟨q8Cert489, q8Check489⟩
  · exact ⟨q8Cert490, q8Check490⟩
  · exact ⟨q8Cert491, q8Check491⟩
  · exact ⟨q8Cert492, q8Check492⟩
  · exact ⟨q8Cert493, q8Check493⟩
  · exact ⟨q8Cert494, q8Check494⟩
  · exact ⟨q8Cert495, q8Check495⟩
#print axioms q8Block30
end SidonClique
