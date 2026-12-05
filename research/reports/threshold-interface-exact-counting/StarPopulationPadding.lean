import Std.Tactic
namespace StarPopulationPadding
theorem threshold_padding (s t B M : Int) (hb : 0 ≤ B) (hM : B < M) :
    M*s+B ≥ M*t ↔ s ≥ t := by
  have mp : 0 < M := by omega
  constructor
  · intro h
    by_cases hn : s ≥ t
    · exact hn
    · have hd : s + 1 ≤ t := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt mp)
      rw [Int.mul_add] at hmul
      omega
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt mp)
    omega

theorem preserve_margin (s t B M : Int) (hb : 0 ≤ B) (hM : B < M) :
    decide (M*s+B ≥ M*t) = decide (s ≥ t) := by
  have h := threshold_padding s t B M hb hM
  by_cases hs : s ≥ t
  · have h' := h.mpr hs
    simp [hs, h']
  · have h' : ¬ M*s+B ≥ M*t := fun hh => hs (h.mp hh)
    simp [hs, h']

#print axioms threshold_padding
#print axioms preserve_margin
end StarPopulationPadding
