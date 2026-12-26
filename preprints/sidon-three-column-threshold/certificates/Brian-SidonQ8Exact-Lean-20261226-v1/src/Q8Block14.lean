import Q8Part14
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block14 (s : ℕ) (hlo : 224 ≤ s) (hhi : s < 240) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert224, q8Check224⟩
  · exact ⟨q8Cert225, q8Check225⟩
  · exact ⟨q8Cert226, q8Check226⟩
  · exact ⟨q8Cert227, q8Check227⟩
  · exact ⟨q8Cert228, q8Check228⟩
  · exact ⟨q8Cert229, q8Check229⟩
  · exact ⟨q8Cert230, q8Check230⟩
  · exact ⟨q8Cert231, q8Check231⟩
  · exact ⟨q8Cert232, q8Check232⟩
  · exact ⟨q8Cert233, q8Check233⟩
  · exact ⟨q8Cert234, q8Check234⟩
  · exact ⟨q8Cert235, q8Check235⟩
  · exact ⟨q8Cert236, q8Check236⟩
  · exact ⟨q8Cert237, q8Check237⟩
  · exact ⟨q8Cert238, q8Check238⟩
  · exact ⟨q8Cert239, q8Check239⟩
#print axioms q8Block14
end SidonClique
