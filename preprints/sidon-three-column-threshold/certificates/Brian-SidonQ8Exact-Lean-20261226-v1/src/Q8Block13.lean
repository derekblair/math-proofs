import Q8Part13
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block13 (s : ℕ) (hlo : 208 ≤ s) (hhi : s < 224) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert208, q8Check208⟩
  · exact ⟨q8Cert209, q8Check209⟩
  · exact ⟨q8Cert210, q8Check210⟩
  · exact ⟨q8Cert211, q8Check211⟩
  · exact ⟨q8Cert212, q8Check212⟩
  · exact ⟨q8Cert213, q8Check213⟩
  · exact ⟨q8Cert214, q8Check214⟩
  · exact ⟨q8Cert215, q8Check215⟩
  · exact ⟨q8Cert216, q8Check216⟩
  · exact ⟨q8Cert217, q8Check217⟩
  · exact ⟨q8Cert218, q8Check218⟩
  · exact ⟨q8Cert219, q8Check219⟩
  · exact ⟨q8Cert220, q8Check220⟩
  · exact ⟨q8Cert221, q8Check221⟩
  · exact ⟨q8Cert222, q8Check222⟩
  · exact ⟨q8Cert223, q8Check223⟩
#print axioms q8Block13
end SidonClique
