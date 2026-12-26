import Q8Part07
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block07 (s : ℕ) (hlo : 112 ≤ s) (hhi : s < 128) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert112, q8Check112⟩
  · exact ⟨q8Cert113, q8Check113⟩
  · exact ⟨q8Cert114, q8Check114⟩
  · exact ⟨q8Cert115, q8Check115⟩
  · exact ⟨q8Cert116, q8Check116⟩
  · exact ⟨q8Cert117, q8Check117⟩
  · exact ⟨q8Cert118, q8Check118⟩
  · exact ⟨q8Cert119, q8Check119⟩
  · exact ⟨q8Cert120, q8Check120⟩
  · exact ⟨q8Cert121, q8Check121⟩
  · exact ⟨q8Cert122, q8Check122⟩
  · exact ⟨q8Cert123, q8Check123⟩
  · exact ⟨q8Cert124, q8Check124⟩
  · exact ⟨q8Cert125, q8Check125⟩
  · exact ⟨q8Cert126, q8Check126⟩
  · exact ⟨q8Cert127, q8Check127⟩
#print axioms q8Block07
end SidonClique
