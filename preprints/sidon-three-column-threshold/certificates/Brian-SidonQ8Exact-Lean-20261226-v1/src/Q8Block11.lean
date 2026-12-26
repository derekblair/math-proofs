import Q8Part11
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block11 (s : ℕ) (hlo : 176 ≤ s) (hhi : s < 192) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert176, q8Check176⟩
  · exact ⟨q8Cert177, q8Check177⟩
  · exact ⟨q8Cert178, q8Check178⟩
  · exact ⟨q8Cert179, q8Check179⟩
  · exact ⟨q8Cert180, q8Check180⟩
  · exact ⟨q8Cert181, q8Check181⟩
  · exact ⟨q8Cert182, q8Check182⟩
  · exact ⟨q8Cert183, q8Check183⟩
  · exact ⟨q8Cert184, q8Check184⟩
  · exact ⟨q8Cert185, q8Check185⟩
  · exact ⟨q8Cert186, q8Check186⟩
  · exact ⟨q8Cert187, q8Check187⟩
  · exact ⟨q8Cert188, q8Check188⟩
  · exact ⟨q8Cert189, q8Check189⟩
  · exact ⟨q8Cert190, q8Check190⟩
  · exact ⟨q8Cert191, q8Check191⟩
#print axioms q8Block11
end SidonClique
