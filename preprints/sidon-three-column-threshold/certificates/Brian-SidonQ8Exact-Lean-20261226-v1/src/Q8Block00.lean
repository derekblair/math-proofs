import Q8Part00
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block00 (s : ℕ) (hlo : 0 ≤ s) (hhi : s < 16) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert000, q8Check000⟩
  · exact ⟨q8Cert001, q8Check001⟩
  · exact ⟨q8Cert002, q8Check002⟩
  · exact ⟨q8Cert003, q8Check003⟩
  · exact ⟨q8Cert004, q8Check004⟩
  · exact ⟨q8Cert005, q8Check005⟩
  · exact ⟨q8Cert006, q8Check006⟩
  · exact ⟨q8Cert007, q8Check007⟩
  · exact ⟨q8Cert008, q8Check008⟩
  · exact ⟨q8Cert009, q8Check009⟩
  · exact ⟨q8Cert010, q8Check010⟩
  · exact ⟨q8Cert011, q8Check011⟩
  · exact ⟨q8Cert012, q8Check012⟩
  · exact ⟨q8Cert013, q8Check013⟩
  · exact ⟨q8Cert014, q8Check014⟩
  · exact ⟨q8Cert015, q8Check015⟩
#print axioms q8Block00
end SidonClique
