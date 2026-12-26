import Mathlib

namespace BinomialAngularKL
open MeasureTheory Set
open scoped BigOperators ENNReal

/-- An exact quadrature interface. Individual cell terms bounded by
a constant times cell measure, dominated by the envelope on disjoint
measurable cells, are bounded by its integral on a containing domain. -/
theorem disjoint_cell_sum_le_integral
    {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    (indices : Finset I) (cell : I → Set X) (domain : Set X)
    (f : X → ℝ) (val terms : I → ℝ)
    (hf : IntegrableOn f domain μ) (hnonneg : ∀ x, 0 ≤ f x)
    (hmeas : ∀ i ∈ indices, MeasurableSet (cell i))
    (hdisj : Set.Pairwise (↑indices : Set I) (fun i j => Disjoint (cell i) (cell j)))
    (hinside : ∀ i ∈ indices, cell i ⊆ domain)
    (hfinite : ∀ i ∈ indices, μ (cell i) ≠ ∞)
    (hbound : ∀ i ∈ indices, terms i ≤ val i * μ.real (cell i))
    (hdom : ∀ i ∈ indices, ∀ x ∈ cell i, val i ≤ f x) :
    ∑ i ∈ indices, terms i ≤ ∫ x in domain, f x ∂μ := by
  calc
    ∑ i ∈ indices, terms i ≤ ∑ i ∈ indices, ∫ x in cell i, f x ∂μ := by
      refine Finset.sum_le_sum fun i hi => (hbound i hi).trans ?_
      exact setIntegral_ge_of_const_le_real (hmeas i hi) (hfinite i hi)
        (hdom i hi) (hf.mono_set (hinside i hi))
    _ = ∫ x in ⋃ i ∈ indices, cell i, f x ∂μ :=
      (integral_biUnion_finset indices hmeas hdisj (fun i hi => hf.mono_set (hinside i hi))).symm
    _ ≤ ∫ x in domain, f x ∂μ := by
      refine setIntegral_mono_set hf (Filter.Eventually.of_forall hnonneg) ?_
      refine (iUnion₂_subset fun i hi => hinside i hi).eventuallySubset

#print axioms disjoint_cell_sum_le_integral
end BinomialAngularKL
