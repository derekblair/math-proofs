import Q8Part29
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block29 (s : ℕ) (hlo : 464 ≤ s) (hhi : s < 480) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert464, q8Check464⟩
  · exact ⟨q8Cert465, q8Check465⟩
  · exact ⟨q8Cert466, q8Check466⟩
  · exact ⟨q8Cert467, q8Check467⟩
  · exact ⟨q8Cert468, q8Check468⟩
  · exact ⟨q8Cert469, q8Check469⟩
  · exact ⟨q8Cert470, q8Check470⟩
  · exact ⟨q8Cert471, q8Check471⟩
  · exact ⟨q8Cert472, q8Check472⟩
  · exact ⟨q8Cert473, q8Check473⟩
  · exact ⟨q8Cert474, q8Check474⟩
  · exact ⟨q8Cert475, q8Check475⟩
  · exact ⟨q8Cert476, q8Check476⟩
  · exact ⟨q8Cert477, q8Check477⟩
  · exact ⟨q8Cert478, q8Check478⟩
  · exact ⟨q8Cert479, q8Check479⟩
#print axioms q8Block29
end SidonClique
