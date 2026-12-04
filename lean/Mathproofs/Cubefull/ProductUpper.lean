import Mathlib

namespace CubefullSearch

/-- The first rectangle upper bound used by the exact dispatcher. -/
theorem product_upper_first (a g loA hiG : ℚ)
    (ha : loA ≤ a) (hg : g ≤ hiG) :
    a * g ≤ loA * g + hiG * a - loA * hiG := by
  have h : 0 ≤ (a - loA) * (hiG - g) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hg)
  calc
    a * g ≤ a * g + (a - loA) * (hiG - g) := le_add_of_nonneg_right h
    _ = loA * g + hiG * a - loA * hiG := by ring

/-- The other rectangle upper bound (the columns are swapped). -/
theorem product_upper_second (a g hiA loG : ℚ)
    (ha : a ≤ hiA) (hg : loG ≤ g) :
    a * g ≤ hiA * g + loG * a - hiA * loG := by
  simpa [mul_comm, add_comm] using product_upper_first g a loG hiA hg ha

end CubefullSearch

#print axioms CubefullSearch.product_upper_first
#print axioms CubefullSearch.product_upper_second
