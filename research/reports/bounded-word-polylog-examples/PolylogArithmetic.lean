import Mathlib

namespace PolylogArithmetic
open Finset

/-- For the square case exact balancing improves any two blocks of
    unequal length by at least two. -/
theorem exchange_squares (x y : ℕ) (h : x+2 ≤ y) :
    (x+1)^2+(y-1)^2+2 ≤ x^2+y^2 := by
  have hy : y-1+1 = y := Nat.sub_add_cancel (by omega)
  nlinarith

theorem square_jensen {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card:ℝ) * (∑ i ∈ s, (a i)^2) := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun (_ : ι) => (1:ℝ)) a)

#print axioms exchange_squares
#print axioms square_jensen
end PolylogArithmetic
