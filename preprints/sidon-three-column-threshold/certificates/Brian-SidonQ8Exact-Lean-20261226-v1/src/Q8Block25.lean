import Q8Part25
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block25 (s : ℕ) (hlo : 400 ≤ s) (hhi : s < 416) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert400, q8Check400⟩
  · exact ⟨q8Cert401, q8Check401⟩
  · exact ⟨q8Cert402, q8Check402⟩
  · exact ⟨q8Cert403, q8Check403⟩
  · exact ⟨q8Cert404, q8Check404⟩
  · exact ⟨q8Cert405, q8Check405⟩
  · exact ⟨q8Cert406, q8Check406⟩
  · exact ⟨q8Cert407, q8Check407⟩
  · exact ⟨q8Cert408, q8Check408⟩
  · exact ⟨q8Cert409, q8Check409⟩
  · exact ⟨q8Cert410, q8Check410⟩
  · exact ⟨q8Cert411, q8Check411⟩
  · exact ⟨q8Cert412, q8Check412⟩
  · exact ⟨q8Cert413, q8Check413⟩
  · exact ⟨q8Cert414, q8Check414⟩
  · exact ⟨q8Cert415, q8Check415⟩
#print axioms q8Block25
end SidonClique
