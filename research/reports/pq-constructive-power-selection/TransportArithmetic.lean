import Mathlib

namespace TransportArithmetic

theorem reverse_accept_right (fₓ fᵧ gᵧ : ℚ) (hdown : fᵧ < fₓ)
    (hg : fᵧ < gᵧ) (hcross : gᵧ ≤ fₓ) (hf : 0 ≤ fᵧ) :
    fₓ*(gᵧ-fᵧ)/(gᵧ*(fₓ-fᵧ)) ≤ 1 := by
  have hp : 0 < gᵧ*(fₓ-fᵧ) := mul_pos (lt_of_le_of_lt hf hg) (sub_pos.mpr hdown)
  apply (div_le_iff₀ hp).2
  rw [one_mul]
  nlinarith [mul_nonneg hf (sub_nonneg.mpr hcross)]

theorem reverse_accept_left (fₓ fᵧ gᵧ : ℚ) (hdown : fₓ < fᵧ)
    (hg : 0 < gᵧ) (hcross : fₓ ≤ gᵧ) (hf : 0 ≤ fᵧ) :
    fₓ*(fᵧ-gᵧ)/(gᵧ*(fᵧ-fₓ)) ≤ 1 := by
  have hp : 0 < gᵧ*(fᵧ-fₓ) := mul_pos hg (sub_pos.mpr hdown)
  apply (div_le_iff₀ hp).2
  rw [one_mul]
  nlinarith [mul_nonneg hf (sub_nonneg.mpr hcross)]

theorem transfer_cell (fₓ fᵧ a b D : ℚ) (h : fₓ ≠ fᵧ) (hD : D ≠ 0) :
    (a*b/(D*(fₓ-fᵧ)))*(fₓ-fᵧ) = a*b/D := by
  field_simp [sub_ne_zero.mpr h]

#print axioms reverse_accept_right
#print axioms reverse_accept_left
#print axioms transfer_cell
end TransportArithmetic
