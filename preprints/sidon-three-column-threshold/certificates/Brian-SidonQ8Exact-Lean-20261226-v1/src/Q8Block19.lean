import Q8Part19
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block19 (s : ℕ) (hlo : 304 ≤ s) (hhi : s < 320) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert304, q8Check304⟩
  · exact ⟨q8Cert305, q8Check305⟩
  · exact ⟨q8Cert306, q8Check306⟩
  · exact ⟨q8Cert307, q8Check307⟩
  · exact ⟨q8Cert308, q8Check308⟩
  · exact ⟨q8Cert309, q8Check309⟩
  · exact ⟨q8Cert310, q8Check310⟩
  · exact ⟨q8Cert311, q8Check311⟩
  · exact ⟨q8Cert312, q8Check312⟩
  · exact ⟨q8Cert313, q8Check313⟩
  · exact ⟨q8Cert314, q8Check314⟩
  · exact ⟨q8Cert315, q8Check315⟩
  · exact ⟨q8Cert316, q8Check316⟩
  · exact ⟨q8Cert317, q8Check317⟩
  · exact ⟨q8Cert318, q8Check318⟩
  · exact ⟨q8Cert319, q8Check319⟩
#print axioms q8Block19
end SidonClique
