import Q8Part24
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block24 (s : ℕ) (hlo : 384 ≤ s) (hhi : s < 400) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert384, q8Check384⟩
  · exact ⟨q8Cert385, q8Check385⟩
  · exact ⟨q8Cert386, q8Check386⟩
  · exact ⟨q8Cert387, q8Check387⟩
  · exact ⟨q8Cert388, q8Check388⟩
  · exact ⟨q8Cert389, q8Check389⟩
  · exact ⟨q8Cert390, q8Check390⟩
  · exact ⟨q8Cert391, q8Check391⟩
  · exact ⟨q8Cert392, q8Check392⟩
  · exact ⟨q8Cert393, q8Check393⟩
  · exact ⟨q8Cert394, q8Check394⟩
  · exact ⟨q8Cert395, q8Check395⟩
  · exact ⟨q8Cert396, q8Check396⟩
  · exact ⟨q8Cert397, q8Check397⟩
  · exact ⟨q8Cert398, q8Check398⟩
  · exact ⟨q8Cert399, q8Check399⟩
#print axioms q8Block24
end SidonClique
