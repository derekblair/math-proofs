import Q8Part09
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block09 (s : ℕ) (hlo : 144 ≤ s) (hhi : s < 160) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert144, q8Check144⟩
  · exact ⟨q8Cert145, q8Check145⟩
  · exact ⟨q8Cert146, q8Check146⟩
  · exact ⟨q8Cert147, q8Check147⟩
  · exact ⟨q8Cert148, q8Check148⟩
  · exact ⟨q8Cert149, q8Check149⟩
  · exact ⟨q8Cert150, q8Check150⟩
  · exact ⟨q8Cert151, q8Check151⟩
  · exact ⟨q8Cert152, q8Check152⟩
  · exact ⟨q8Cert153, q8Check153⟩
  · exact ⟨q8Cert154, q8Check154⟩
  · exact ⟨q8Cert155, q8Check155⟩
  · exact ⟨q8Cert156, q8Check156⟩
  · exact ⟨q8Cert157, q8Check157⟩
  · exact ⟨q8Cert158, q8Check158⟩
  · exact ⟨q8Cert159, q8Check159⟩
#print axioms q8Block09
end SidonClique
