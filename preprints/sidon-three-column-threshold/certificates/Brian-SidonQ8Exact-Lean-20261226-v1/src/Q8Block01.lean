import Q8Part01
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block01 (s : ℕ) (hlo : 16 ≤ s) (hhi : s < 32) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert016, q8Check016⟩
  · exact ⟨q8Cert017, q8Check017⟩
  · exact ⟨q8Cert018, q8Check018⟩
  · exact ⟨q8Cert019, q8Check019⟩
  · exact ⟨q8Cert020, q8Check020⟩
  · exact ⟨q8Cert021, q8Check021⟩
  · exact ⟨q8Cert022, q8Check022⟩
  · exact ⟨q8Cert023, q8Check023⟩
  · exact ⟨q8Cert024, q8Check024⟩
  · exact ⟨q8Cert025, q8Check025⟩
  · exact ⟨q8Cert026, q8Check026⟩
  · exact ⟨q8Cert027, q8Check027⟩
  · exact ⟨q8Cert028, q8Check028⟩
  · exact ⟨q8Cert029, q8Check029⟩
  · exact ⟨q8Cert030, q8Check030⟩
  · exact ⟨q8Cert031, q8Check031⟩
#print axioms q8Block01
end SidonClique
