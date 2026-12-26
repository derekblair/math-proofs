import Lean

namespace LandmarkCorrection
theorem conditional_exact (a b : Int) (same : Prop) [Decidable same]
    (h : same → a = b) : a + (if same then 0 else b - a) = b := by
  split
  · rename_i hs
    rw [Int.add_zero, h hs]
  · omega

theorem gap_coverage (lo v c hi : Int) (hlo : lo < c) (hhi : c ≤ hi)
    (changed : (v ≤ lo) ≠ (v < c)) : lo < v ∧ v < hi := by
  have h1 : ¬ v ≤ lo := by
    intro hv
    have hv' : v < c := by omega
    exact changed (propext ⟨fun _ => hv', fun _ => hv⟩)
  have h2 : v < c := by
    by_cases hv : v < c
    · exact hv
    · exact False.elim (changed (propext ⟨fun hz => False.elim (h1 hz), fun hz => False.elim (hv hz)⟩))
  omega
#print axioms conditional_exact
#print axioms gap_coverage
end LandmarkCorrection
