import Q8Part31
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block31 (s : ℕ) (hlo : 496 ≤ s) (hhi : s < 512) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert496, q8Check496⟩
  · exact ⟨q8Cert497, q8Check497⟩
  · exact ⟨q8Cert498, q8Check498⟩
  · exact ⟨q8Cert499, q8Check499⟩
  · exact ⟨q8Cert500, q8Check500⟩
  · exact ⟨q8Cert501, q8Check501⟩
  · exact ⟨q8Cert502, q8Check502⟩
  · exact ⟨q8Cert503, q8Check503⟩
  · exact ⟨q8Cert504, q8Check504⟩
  · exact ⟨q8Cert505, q8Check505⟩
  · exact ⟨q8Cert506, q8Check506⟩
  · exact ⟨q8Cert507, q8Check507⟩
  · exact ⟨q8Cert508, q8Check508⟩
  · exact ⟨q8Cert509, q8Check509⟩
  · exact ⟨q8Cert510, q8Check510⟩
  · exact ⟨q8Cert511, q8Check511⟩
#print axioms q8Block31
end SidonClique
