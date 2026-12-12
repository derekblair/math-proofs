import Mathlib

open scoped BigOperators
namespace RowForcing

/-- If a linear combination of equation rows is the coordinate
functional at j, the same combination of right-hand sides gives
the actual coordinate. Valid even for an underdetermined full system. -/
theorem exact_coordinate {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [CommSemiring K] (A : ι → κ → K) (b : ι → K)
    (v : κ → K) (u : ι → K) (j : κ)
    (eqs : ∀ i, (∑ k, A i k * v k)=b i)
    (dual : ∀ k, (∑ i, u i*A i k)=if k=j then 1 else 0) :
    v j=∑ i, u i * b i := by
  calc
    v j = ∑ k, (if k=j then 1 else 0) * v k := by simp
    _ = ∑ k, (∑ i, u i*A i k)*v k := by simp [dual]
    _ = ∑ k, ∑ i, u i * (A i k*v k) := by
      simp only [Finset.sum_mul,mul_assoc]
    _ = ∑ i, ∑ k, u i * (A i k*v k) := Finset.sum_comm
    _ = ∑ i, u i * b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum,eqs]

#print axioms exact_coordinate
end RowForcing
