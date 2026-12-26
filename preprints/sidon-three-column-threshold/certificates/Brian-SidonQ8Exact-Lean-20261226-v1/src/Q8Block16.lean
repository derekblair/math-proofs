import Q8Part16
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block16 (s : ℕ) (hlo : 256 ≤ s) (hhi : s < 272) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert256, q8Check256⟩
  · exact ⟨q8Cert257, q8Check257⟩
  · exact ⟨q8Cert258, q8Check258⟩
  · exact ⟨q8Cert259, q8Check259⟩
  · exact ⟨q8Cert260, q8Check260⟩
  · exact ⟨q8Cert261, q8Check261⟩
  · exact ⟨q8Cert262, q8Check262⟩
  · exact ⟨q8Cert263, q8Check263⟩
  · exact ⟨q8Cert264, q8Check264⟩
  · exact ⟨q8Cert265, q8Check265⟩
  · exact ⟨q8Cert266, q8Check266⟩
  · exact ⟨q8Cert267, q8Check267⟩
  · exact ⟨q8Cert268, q8Check268⟩
  · exact ⟨q8Cert269, q8Check269⟩
  · exact ⟨q8Cert270, q8Check270⟩
  · exact ⟨q8Cert271, q8Check271⟩
#print axioms q8Block16
end SidonClique
