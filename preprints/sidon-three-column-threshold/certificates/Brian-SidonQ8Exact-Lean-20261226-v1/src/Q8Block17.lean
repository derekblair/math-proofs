import Q8Part17
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block17 (s : ℕ) (hlo : 272 ≤ s) (hhi : s < 288) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert272, q8Check272⟩
  · exact ⟨q8Cert273, q8Check273⟩
  · exact ⟨q8Cert274, q8Check274⟩
  · exact ⟨q8Cert275, q8Check275⟩
  · exact ⟨q8Cert276, q8Check276⟩
  · exact ⟨q8Cert277, q8Check277⟩
  · exact ⟨q8Cert278, q8Check278⟩
  · exact ⟨q8Cert279, q8Check279⟩
  · exact ⟨q8Cert280, q8Check280⟩
  · exact ⟨q8Cert281, q8Check281⟩
  · exact ⟨q8Cert282, q8Check282⟩
  · exact ⟨q8Cert283, q8Check283⟩
  · exact ⟨q8Cert284, q8Check284⟩
  · exact ⟨q8Cert285, q8Check285⟩
  · exact ⟨q8Cert286, q8Check286⟩
  · exact ⟨q8Cert287, q8Check287⟩
#print axioms q8Block17
end SidonClique
