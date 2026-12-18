import Init
namespace MathProofs.Research.ThresholdSlice
theorem slice_weak (s k p t : Int) (hk : 0 < k) (lo : -k < s) (hi : s < k) :
    (0 ≤ s + k * (p-t)) ↔ t < p ∨ p = t ∧ 0 ≤ s := by
  by_cases h : p = t
  · subst p
    simp
  · by_cases hp : t < p
    · have hp' : 1 ≤ p-t := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hp' (show 0 ≤ k by omega)
      simp [hp]
      omega
    · have hp' : p-t ≤ -1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hp' (show 0 ≤ k by omega)
      simp [hp,h]
      omega
theorem signed_guard (s w t : Int) (below above : Bool)
    (t0 : 0 < t) (tw : t ≤ w)
    (separate : below = true → above = false)
    (lo : below = true → s = 0) (hi : above = true → s = w) :
    (t ≤ s - (if above then w+1 else 0)) ↔
       below = false ∧ above = false ∧ t ≤ s := by
  cases below <;> cases above <;> simp_all <;> omega
#print axioms slice_weak
#print axioms signed_guard
end MathProofs.Research.ThresholdSlice
