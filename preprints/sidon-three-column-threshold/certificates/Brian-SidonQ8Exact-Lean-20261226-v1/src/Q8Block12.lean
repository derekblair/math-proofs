import Q8Part12
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block12 (s : ℕ) (hlo : 192 ≤ s) (hhi : s < 208) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert192, q8Check192⟩
  · exact ⟨q8Cert193, q8Check193⟩
  · exact ⟨q8Cert194, q8Check194⟩
  · exact ⟨q8Cert195, q8Check195⟩
  · exact ⟨q8Cert196, q8Check196⟩
  · exact ⟨q8Cert197, q8Check197⟩
  · exact ⟨q8Cert198, q8Check198⟩
  · exact ⟨q8Cert199, q8Check199⟩
  · exact ⟨q8Cert200, q8Check200⟩
  · exact ⟨q8Cert201, q8Check201⟩
  · exact ⟨q8Cert202, q8Check202⟩
  · exact ⟨q8Cert203, q8Check203⟩
  · exact ⟨q8Cert204, q8Check204⟩
  · exact ⟨q8Cert205, q8Check205⟩
  · exact ⟨q8Cert206, q8Check206⟩
  · exact ⟨q8Cert207, q8Check207⟩
#print axioms q8Block12
end SidonClique
