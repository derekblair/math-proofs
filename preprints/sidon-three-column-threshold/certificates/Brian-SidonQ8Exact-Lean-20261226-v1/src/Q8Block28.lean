import Q8Part28
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block28 (s : ℕ) (hlo : 448 ≤ s) (hhi : s < 464) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert448, q8Check448⟩
  · exact ⟨q8Cert449, q8Check449⟩
  · exact ⟨q8Cert450, q8Check450⟩
  · exact ⟨q8Cert451, q8Check451⟩
  · exact ⟨q8Cert452, q8Check452⟩
  · exact ⟨q8Cert453, q8Check453⟩
  · exact ⟨q8Cert454, q8Check454⟩
  · exact ⟨q8Cert455, q8Check455⟩
  · exact ⟨q8Cert456, q8Check456⟩
  · exact ⟨q8Cert457, q8Check457⟩
  · exact ⟨q8Cert458, q8Check458⟩
  · exact ⟨q8Cert459, q8Check459⟩
  · exact ⟨q8Cert460, q8Check460⟩
  · exact ⟨q8Cert461, q8Check461⟩
  · exact ⟨q8Cert462, q8Check462⟩
  · exact ⟨q8Cert463, q8Check463⟩
#print axioms q8Block28
end SidonClique
