import Q8Part15
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block15 (s : ℕ) (hlo : 240 ≤ s) (hhi : s < 256) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert240, q8Check240⟩
  · exact ⟨q8Cert241, q8Check241⟩
  · exact ⟨q8Cert242, q8Check242⟩
  · exact ⟨q8Cert243, q8Check243⟩
  · exact ⟨q8Cert244, q8Check244⟩
  · exact ⟨q8Cert245, q8Check245⟩
  · exact ⟨q8Cert246, q8Check246⟩
  · exact ⟨q8Cert247, q8Check247⟩
  · exact ⟨q8Cert248, q8Check248⟩
  · exact ⟨q8Cert249, q8Check249⟩
  · exact ⟨q8Cert250, q8Check250⟩
  · exact ⟨q8Cert251, q8Check251⟩
  · exact ⟨q8Cert252, q8Check252⟩
  · exact ⟨q8Cert253, q8Check253⟩
  · exact ⟨q8Cert254, q8Check254⟩
  · exact ⟨q8Cert255, q8Check255⟩
#print axioms q8Block15
end SidonClique
