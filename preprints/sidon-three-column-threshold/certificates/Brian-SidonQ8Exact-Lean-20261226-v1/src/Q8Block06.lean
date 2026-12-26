import Q8Part06
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block06 (s : ℕ) (hlo : 96 ≤ s) (hhi : s < 112) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert096, q8Check096⟩
  · exact ⟨q8Cert097, q8Check097⟩
  · exact ⟨q8Cert098, q8Check098⟩
  · exact ⟨q8Cert099, q8Check099⟩
  · exact ⟨q8Cert100, q8Check100⟩
  · exact ⟨q8Cert101, q8Check101⟩
  · exact ⟨q8Cert102, q8Check102⟩
  · exact ⟨q8Cert103, q8Check103⟩
  · exact ⟨q8Cert104, q8Check104⟩
  · exact ⟨q8Cert105, q8Check105⟩
  · exact ⟨q8Cert106, q8Check106⟩
  · exact ⟨q8Cert107, q8Check107⟩
  · exact ⟨q8Cert108, q8Check108⟩
  · exact ⟨q8Cert109, q8Check109⟩
  · exact ⟨q8Cert110, q8Check110⟩
  · exact ⟨q8Cert111, q8Check111⟩
#print axioms q8Block06
end SidonClique
