import Q8Part23
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block23 (s : ℕ) (hlo : 368 ≤ s) (hhi : s < 384) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert368, q8Check368⟩
  · exact ⟨q8Cert369, q8Check369⟩
  · exact ⟨q8Cert370, q8Check370⟩
  · exact ⟨q8Cert371, q8Check371⟩
  · exact ⟨q8Cert372, q8Check372⟩
  · exact ⟨q8Cert373, q8Check373⟩
  · exact ⟨q8Cert374, q8Check374⟩
  · exact ⟨q8Cert375, q8Check375⟩
  · exact ⟨q8Cert376, q8Check376⟩
  · exact ⟨q8Cert377, q8Check377⟩
  · exact ⟨q8Cert378, q8Check378⟩
  · exact ⟨q8Cert379, q8Check379⟩
  · exact ⟨q8Cert380, q8Check380⟩
  · exact ⟨q8Cert381, q8Check381⟩
  · exact ⟨q8Cert382, q8Check382⟩
  · exact ⟨q8Cert383, q8Check383⟩
#print axioms q8Block23
end SidonClique
