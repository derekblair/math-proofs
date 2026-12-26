import Q8Part21
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block21 (s : ℕ) (hlo : 336 ≤ s) (hhi : s < 352) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert336, q8Check336⟩
  · exact ⟨q8Cert337, q8Check337⟩
  · exact ⟨q8Cert338, q8Check338⟩
  · exact ⟨q8Cert339, q8Check339⟩
  · exact ⟨q8Cert340, q8Check340⟩
  · exact ⟨q8Cert341, q8Check341⟩
  · exact ⟨q8Cert342, q8Check342⟩
  · exact ⟨q8Cert343, q8Check343⟩
  · exact ⟨q8Cert344, q8Check344⟩
  · exact ⟨q8Cert345, q8Check345⟩
  · exact ⟨q8Cert346, q8Check346⟩
  · exact ⟨q8Cert347, q8Check347⟩
  · exact ⟨q8Cert348, q8Check348⟩
  · exact ⟨q8Cert349, q8Check349⟩
  · exact ⟨q8Cert350, q8Check350⟩
  · exact ⟨q8Cert351, q8Check351⟩
#print axioms q8Block21
end SidonClique
