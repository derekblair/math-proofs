import Q8Part02
import Mathlib.Tactic.IntervalCases
namespace SidonClique
theorem q8Block02 (s : ℕ) (hlo : 32 ≤ s) (hhi : s < 48) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  interval_cases s
  · exact ⟨q8Cert032, q8Check032⟩
  · exact ⟨q8Cert033, q8Check033⟩
  · exact ⟨q8Cert034, q8Check034⟩
  · exact ⟨q8Cert035, q8Check035⟩
  · exact ⟨q8Cert036, q8Check036⟩
  · exact ⟨q8Cert037, q8Check037⟩
  · exact ⟨q8Cert038, q8Check038⟩
  · exact ⟨q8Cert039, q8Check039⟩
  · exact ⟨q8Cert040, q8Check040⟩
  · exact ⟨q8Cert041, q8Check041⟩
  · exact ⟨q8Cert042, q8Check042⟩
  · exact ⟨q8Cert043, q8Check043⟩
  · exact ⟨q8Cert044, q8Check044⟩
  · exact ⟨q8Cert045, q8Check045⟩
  · exact ⟨q8Cert046, q8Check046⟩
  · exact ⟨q8Cert047, q8Check047⟩
#print axioms q8Block02
end SidonClique
