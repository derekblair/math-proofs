import Q8Part27
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block27 (s : ℕ) (hlo : 432 ≤ s) (hhi : s < 448) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert432, q8Check432⟩
  · exact ⟨q8Cert433, q8Check433⟩
  · exact ⟨q8Cert434, q8Check434⟩
  · exact ⟨q8Cert435, q8Check435⟩
  · exact ⟨q8Cert436, q8Check436⟩
  · exact ⟨q8Cert437, q8Check437⟩
  · exact ⟨q8Cert438, q8Check438⟩
  · exact ⟨q8Cert439, q8Check439⟩
  · exact ⟨q8Cert440, q8Check440⟩
  · exact ⟨q8Cert441, q8Check441⟩
  · exact ⟨q8Cert442, q8Check442⟩
  · exact ⟨q8Cert443, q8Check443⟩
  · exact ⟨q8Cert444, q8Check444⟩
  · exact ⟨q8Cert445, q8Check445⟩
  · exact ⟨q8Cert446, q8Check446⟩
  · exact ⟨q8Cert447, q8Check447⟩
#print axioms q8Block27
end SidonClique
