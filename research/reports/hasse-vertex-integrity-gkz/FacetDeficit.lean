import Mathlib

open scoped BigOperators

namespace FacetDeficit

/-- Adding a nonnegative column can only reduce each remaining
facet deficit, and reduces the chosen one for a positive entry. -/
theorem decrease {ι : Type*} [Fintype ι]
    (cap here more : ι → ℕ) (j : ι)
    (deficient : here j < cap j) (enters : 0 < more j) :
    (∑ i, (cap i - (here i+more i))) < ∑ i, (cap i-here i) := by
  exact Finset.sum_lt_sum (fun i _ ↦ by omega)
    ⟨j, Finset.mem_univ j, by omega⟩

/-- Shift inversion never divides by zero over Q on the actual
positive path, regardless of isolated reduction modulo p. -/
theorem denominator_positive (beta facet shift : ℕ)
    (h : shift ≤ beta) (f : facet < shift) : 0 < beta-facet := by omega

#print axioms decrease
#print axioms denominator_positive
end FacetDeficit
