import Q8Part05
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block05 (s : ℕ) (hlo : 80 ≤ s) (hhi : s < 96) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert080, q8Check080⟩
  · exact ⟨q8Cert081, q8Check081⟩
  · exact ⟨q8Cert082, q8Check082⟩
  · exact ⟨q8Cert083, q8Check083⟩
  · exact ⟨q8Cert084, q8Check084⟩
  · exact ⟨q8Cert085, q8Check085⟩
  · exact ⟨q8Cert086, q8Check086⟩
  · exact ⟨q8Cert087, q8Check087⟩
  · exact ⟨q8Cert088, q8Check088⟩
  · exact ⟨q8Cert089, q8Check089⟩
  · exact ⟨q8Cert090, q8Check090⟩
  · exact ⟨q8Cert091, q8Check091⟩
  · exact ⟨q8Cert092, q8Check092⟩
  · exact ⟨q8Cert093, q8Check093⟩
  · exact ⟨q8Cert094, q8Check094⟩
  · exact ⟨q8Cert095, q8Check095⟩
#print axioms q8Block05
end SidonClique
