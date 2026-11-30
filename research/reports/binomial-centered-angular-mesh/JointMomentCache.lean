namespace AgrawalIV1.JointCover
open JointTaylor

theorem coeffCache_correct {j : ℕ} (hj : j < 9) : coeffCache j = moment12 j := by
  interval_cases j <;> decide +kernel

theorem kernelPoly_correct (z : ℚ) : kernelPoly z = polynomialBound12 z := by
  unfold kernelPoly polynomialBound12
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeffCache_correct (Finset.mem_range.1 hj)]

#print axioms kernelPoly_correct
end AgrawalIV1.JointCover
