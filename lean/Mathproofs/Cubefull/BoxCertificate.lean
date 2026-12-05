import Mathlib

open scoped BigOperators

namespace CubefullSearch

/-- A nonnegative weighted combination of the inequalities is inconsistent
on a unit box if the minimum combined affine expression is positive. -/
theorem box_certificate {m n : ℕ}
    (A : Fin m → Fin n → ℚ) (b y : Fin m → ℚ)
    (hy : ∀ i, 0 ≤ y i)
    (hc : 0 < (∑ j, min 0 (∑ i, y i * A i j)) + ∑ i, y i * b i) :
    ¬ ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (∀ i, (∑ j, A i j * x j) + b i ≤ 0) := by
  rintro ⟨x, hx, hrows⟩
  have hcols (j : Fin n) :
      min 0 (∑ i, y i * A i j) ≤ (∑ i, y i * A i j) * x j := by
    let c : ℚ := ∑ i, y i * A i j
    change min 0 c ≤ c * x j
    by_cases hp : 0 ≤ c
    · rw [min_eq_left hp]
      exact mul_nonneg hp (hx j).1
    · have hn : c ≤ 0 := le_of_not_ge hp
      rw [min_eq_right hn]
      calc
        c = c * 1 := (mul_one c).symm
        _ ≤ c * x j := mul_le_mul_of_nonpos_left (hx j).2 hn
  have hweight :
      (∑ i, y i * ((∑ j, A i j * x j) + b i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (hy i) (hrows i)
  have hswap :
      (∑ i, y i * ((∑ j, A i j * x j) + b i)) =
      (∑ j, (∑ i, y i * A i j) * x j) + ∑ i, y i * b i := by
    have hmain :
        (∑ i, ∑ j, y i * (A i j * x j)) =
        ∑ j, (∑ i, y i * A i j) * x j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, hmain]
  rw [hswap] at hweight
  have hsum :
      (∑ j, min 0 (∑ i, y i * A i j)) ≤
      ∑ j, (∑ i, y i * A i j) * x j := by
    apply Finset.sum_le_sum
    intro j _
    exact hcols j
  have hsumWithConstant :
      (∑ j, min 0 (∑ i, y i * A i j)) + (∑ i, y i * b i) ≤
      (∑ j, (∑ i, y i * A i j) * x j) + (∑ i, y i * b i) :=
    add_le_add hsum (le_refl _)
  exact (not_lt_of_ge (le_trans hsumWithConstant hweight)) hc
end CubefullSearch

#print axioms CubefullSearch.box_certificate
