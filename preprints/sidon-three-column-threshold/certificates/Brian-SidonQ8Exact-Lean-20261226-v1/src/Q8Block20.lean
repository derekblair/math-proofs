import Q8Part20
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block20 (s : ℕ) (hlo : 320 ≤ s) (hhi : s < 336) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert320, q8Check320⟩
  · exact ⟨q8Cert321, q8Check321⟩
  · exact ⟨q8Cert322, q8Check322⟩
  · exact ⟨q8Cert323, q8Check323⟩
  · exact ⟨q8Cert324, q8Check324⟩
  · exact ⟨q8Cert325, q8Check325⟩
  · exact ⟨q8Cert326, q8Check326⟩
  · exact ⟨q8Cert327, q8Check327⟩
  · exact ⟨q8Cert328, q8Check328⟩
  · exact ⟨q8Cert329, q8Check329⟩
  · exact ⟨q8Cert330, q8Check330⟩
  · exact ⟨q8Cert331, q8Check331⟩
  · exact ⟨q8Cert332, q8Check332⟩
  · exact ⟨q8Cert333, q8Check333⟩
  · exact ⟨q8Cert334, q8Check334⟩
  · exact ⟨q8Cert335, q8Check335⟩
#print axioms q8Block20
end SidonClique
