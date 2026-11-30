import Mathlib

namespace RoleDensity

def weight (c d x : ℚ) := d - max c x
def ratio (b c d x : ℚ) := weight c d x / (b-x)

theorem weight_nonincreasing {c d x y : ℚ} (h : x≤y) :
    weight c d y≤weight c d x := by
  exact sub_le_sub_left (max_le_max le_rfl h) d

/-- A first endpoint's conditional density lies between the uniform and
minimum-of-two profiles in likelihood ratio order. This checks the
nontrivial ratio condition on the common support. -/
theorem ratio_nondecreasing {b c d x y : ℚ} (hbd : b≤d) (hcd : c≤d)
    (hxy : x≤y) (hyb : y<b) : ratio b c d x≤ratio b c d y := by
  have hx : 0<b-x := sub_pos.mpr (lt_of_le_of_lt hxy hyb)
  have hy : 0<b-y := sub_pos.mpr hyb
  have hnum : 0≤d-c := sub_nonneg.mpr hcd
  have hnd : 0≤d-b := sub_nonneg.mpr hbd
  have eq (t : ℚ) (ht : 0<b-t) :
      ratio b c d t = min ((d-c)/(b-t)) (1+(d-b)/(b-t)) := by
    have e : (d-t)/(b-t)=1+(d-b)/(b-t) := by
      apply (div_eq_iff (ne_of_gt ht)).mpr
      rw [add_mul,one_mul,div_mul_cancel₀ _ (ne_of_gt ht)]
      ring
    by_cases h : t≤c
    · rw [ratio,weight,max_eq_left h,min_eq_left]
      rw [←e]
      exact div_le_div_of_nonneg_right (sub_le_sub_left h d) ht.le
    · have hc : c≤t := le_of_lt (lt_of_not_ge h)
      rw [ratio,weight,max_eq_right hc,e,min_eq_right]
      rw [←e]
      exact div_le_div_of_nonneg_right (sub_le_sub_left hc d) ht.le
  rw [eq x hx,eq y hy]
  have hden : b-y≤b-x := sub_le_sub_left hxy b
  exact min_le_min (div_le_div_of_nonneg_left hnum hy hden)
    (by simpa [add_comm] using add_le_add_left (div_le_div_of_nonneg_left hnd hy hden) (1:ℚ))

#print axioms weight_nonincreasing
#print axioms ratio_nondecreasing
end RoleDensity
