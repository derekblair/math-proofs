import Q8Part03
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block03 (s : ℕ) (hlo : 48 ≤ s) (hhi : s < 64) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert048, q8Check048⟩
  · exact ⟨q8Cert049, q8Check049⟩
  · exact ⟨q8Cert050, q8Check050⟩
  · exact ⟨q8Cert051, q8Check051⟩
  · exact ⟨q8Cert052, q8Check052⟩
  · exact ⟨q8Cert053, q8Check053⟩
  · exact ⟨q8Cert054, q8Check054⟩
  · exact ⟨q8Cert055, q8Check055⟩
  · exact ⟨q8Cert056, q8Check056⟩
  · exact ⟨q8Cert057, q8Check057⟩
  · exact ⟨q8Cert058, q8Check058⟩
  · exact ⟨q8Cert059, q8Check059⟩
  · exact ⟨q8Cert060, q8Check060⟩
  · exact ⟨q8Cert061, q8Check061⟩
  · exact ⟨q8Cert062, q8Check062⟩
  · exact ⟨q8Cert063, q8Check063⟩
#print axioms q8Block03
end SidonClique
