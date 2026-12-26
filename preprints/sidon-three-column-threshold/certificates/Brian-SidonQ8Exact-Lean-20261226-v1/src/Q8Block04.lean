import Q8Part04
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block04 (s : ℕ) (hlo : 64 ≤ s) (hhi : s < 80) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert064, q8Check064⟩
  · exact ⟨q8Cert065, q8Check065⟩
  · exact ⟨q8Cert066, q8Check066⟩
  · exact ⟨q8Cert067, q8Check067⟩
  · exact ⟨q8Cert068, q8Check068⟩
  · exact ⟨q8Cert069, q8Check069⟩
  · exact ⟨q8Cert070, q8Check070⟩
  · exact ⟨q8Cert071, q8Check071⟩
  · exact ⟨q8Cert072, q8Check072⟩
  · exact ⟨q8Cert073, q8Check073⟩
  · exact ⟨q8Cert074, q8Check074⟩
  · exact ⟨q8Cert075, q8Check075⟩
  · exact ⟨q8Cert076, q8Check076⟩
  · exact ⟨q8Cert077, q8Check077⟩
  · exact ⟨q8Cert078, q8Check078⟩
  · exact ⟨q8Cert079, q8Check079⟩
#print axioms q8Block04
end SidonClique
