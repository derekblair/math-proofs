import Q8Part18
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block18 (s : ℕ) (hlo : 288 ≤ s) (hhi : s < 304) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert288, q8Check288⟩
  · exact ⟨q8Cert289, q8Check289⟩
  · exact ⟨q8Cert290, q8Check290⟩
  · exact ⟨q8Cert291, q8Check291⟩
  · exact ⟨q8Cert292, q8Check292⟩
  · exact ⟨q8Cert293, q8Check293⟩
  · exact ⟨q8Cert294, q8Check294⟩
  · exact ⟨q8Cert295, q8Check295⟩
  · exact ⟨q8Cert296, q8Check296⟩
  · exact ⟨q8Cert297, q8Check297⟩
  · exact ⟨q8Cert298, q8Check298⟩
  · exact ⟨q8Cert299, q8Check299⟩
  · exact ⟨q8Cert300, q8Check300⟩
  · exact ⟨q8Cert301, q8Check301⟩
  · exact ⟨q8Cert302, q8Check302⟩
  · exact ⟨q8Cert303, q8Check303⟩
#print axioms q8Block18
end SidonClique
