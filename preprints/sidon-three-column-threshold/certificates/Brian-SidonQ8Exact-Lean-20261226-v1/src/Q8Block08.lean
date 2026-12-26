import Q8Part08
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block08 (s : ℕ) (hlo : 128 ≤ s) (hhi : s < 144) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert128, q8Check128⟩
  · exact ⟨q8Cert129, q8Check129⟩
  · exact ⟨q8Cert130, q8Check130⟩
  · exact ⟨q8Cert131, q8Check131⟩
  · exact ⟨q8Cert132, q8Check132⟩
  · exact ⟨q8Cert133, q8Check133⟩
  · exact ⟨q8Cert134, q8Check134⟩
  · exact ⟨q8Cert135, q8Check135⟩
  · exact ⟨q8Cert136, q8Check136⟩
  · exact ⟨q8Cert137, q8Check137⟩
  · exact ⟨q8Cert138, q8Check138⟩
  · exact ⟨q8Cert139, q8Check139⟩
  · exact ⟨q8Cert140, q8Check140⟩
  · exact ⟨q8Cert141, q8Check141⟩
  · exact ⟨q8Cert142, q8Check142⟩
  · exact ⟨q8Cert143, q8Check143⟩
#print axioms q8Block08
end SidonClique
