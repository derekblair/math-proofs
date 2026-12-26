import Q8Part10
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block10 (s : ℕ) (hlo : 160 ≤ s) (hhi : s < 176) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert160, q8Check160⟩
  · exact ⟨q8Cert161, q8Check161⟩
  · exact ⟨q8Cert162, q8Check162⟩
  · exact ⟨q8Cert163, q8Check163⟩
  · exact ⟨q8Cert164, q8Check164⟩
  · exact ⟨q8Cert165, q8Check165⟩
  · exact ⟨q8Cert166, q8Check166⟩
  · exact ⟨q8Cert167, q8Check167⟩
  · exact ⟨q8Cert168, q8Check168⟩
  · exact ⟨q8Cert169, q8Check169⟩
  · exact ⟨q8Cert170, q8Check170⟩
  · exact ⟨q8Cert171, q8Check171⟩
  · exact ⟨q8Cert172, q8Check172⟩
  · exact ⟨q8Cert173, q8Check173⟩
  · exact ⟨q8Cert174, q8Check174⟩
  · exact ⟨q8Cert175, q8Check175⟩
#print axioms q8Block10
end SidonClique
