import Q8Part26
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block26 (s : ℕ) (hlo : 416 ≤ s) (hhi : s < 432) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert416, q8Check416⟩
  · exact ⟨q8Cert417, q8Check417⟩
  · exact ⟨q8Cert418, q8Check418⟩
  · exact ⟨q8Cert419, q8Check419⟩
  · exact ⟨q8Cert420, q8Check420⟩
  · exact ⟨q8Cert421, q8Check421⟩
  · exact ⟨q8Cert422, q8Check422⟩
  · exact ⟨q8Cert423, q8Check423⟩
  · exact ⟨q8Cert424, q8Check424⟩
  · exact ⟨q8Cert425, q8Check425⟩
  · exact ⟨q8Cert426, q8Check426⟩
  · exact ⟨q8Cert427, q8Check427⟩
  · exact ⟨q8Cert428, q8Check428⟩
  · exact ⟨q8Cert429, q8Check429⟩
  · exact ⟨q8Cert430, q8Check430⟩
  · exact ⟨q8Cert431, q8Check431⟩
#print axioms q8Block26
end SidonClique
