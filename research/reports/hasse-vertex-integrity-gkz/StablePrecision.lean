import Mathlib

namespace StablePrecision

/-- If two numerators are congruent to precision p^(v+1) and both
contain p^v, the deflated numerators remain congruent mod p. -/
theorem strip_precision (p : ℤ) (hp : p ≠ 0) (v : ℕ)
    (A B k : ℤ) (h : p^v*A - p^v*B = p^(v+1)*k) :
    A-B = p*k := by
  apply mul_left_cancel₀ (pow_ne_zero v hp)
  calc
    p^v*(A-B) = p^v*A - p^v*B := by ring
    _ = p^(v+1)*k := h
    _ = p^v*(p*k) := by rw [pow_succ]; ring

/-- A pivot-free block quotient computed on a compatible common
denominator yields the same value after clearing that denominator. -/
theorem common_denominator_two {K : Type*} [Field K] (a b x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    a/x + b/y = (a*y+b*x)/(x*y) := by field_simp

#print axioms strip_precision
#print axioms common_denominator_two
end StablePrecision
