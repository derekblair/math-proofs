import Q8Part22
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block22 (s : ℕ) (hlo : 352 ≤ s) (hhi : s < 368) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert352, q8Check352⟩
  · exact ⟨q8Cert353, q8Check353⟩
  · exact ⟨q8Cert354, q8Check354⟩
  · exact ⟨q8Cert355, q8Check355⟩
  · exact ⟨q8Cert356, q8Check356⟩
  · exact ⟨q8Cert357, q8Check357⟩
  · exact ⟨q8Cert358, q8Check358⟩
  · exact ⟨q8Cert359, q8Check359⟩
  · exact ⟨q8Cert360, q8Check360⟩
  · exact ⟨q8Cert361, q8Check361⟩
  · exact ⟨q8Cert362, q8Check362⟩
  · exact ⟨q8Cert363, q8Check363⟩
  · exact ⟨q8Cert364, q8Check364⟩
  · exact ⟨q8Cert365, q8Check365⟩
  · exact ⟨q8Cert366, q8Check366⟩
  · exact ⟨q8Cert367, q8Check367⟩
#print axioms q8Block22
end SidonClique
