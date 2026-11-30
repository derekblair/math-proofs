import Mathlib.Analysis.MeanInequalities

/- Finite local log-sum inequality used by the selected-level pruning proof. -/
namespace AmbiguityRational

theorem weighted_log_sum
    {ι : Type*} (s : Finset ι) (p a : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (ha : ∀ i ∈ s, 0 < a i)
    (hP : ∑ i ∈ s, p i = 1) (hA : 0 < ∑ i ∈ s, a i) :
    (∑ i ∈ s, p i * (Real.log (a i) - Real.log (p i))) ≤
      Real.log (∑ i ∈ s, a i) := by
  let A : ℝ := ∑ i ∈ s, a i
  have hA' : 0 < A := hA
  let q : ι → ℝ := fun i => a i / A
  have hq : ∀ i ∈ s, 0 < q i := fun i hi => div_pos (ha i hi) hA'
  have hQ : ∑ i ∈ s, q i = 1 := by
    dsimp [q]
    rw [← Finset.sum_div]
    exact div_self hA'.ne'
  have hterm : ∀ i ∈ s,
      p i * (Real.log (a i) - Real.log (p i) - Real.log A) ≤ q i - p i := by
    intro i hi
    have hp' := hp i hi
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hq i hi) hp')) hp'.le
    rw [Real.log_div (hq i hi).ne' hp'.ne'] at h
    have hlog : Real.log (q i) = Real.log (a i) - Real.log A :=
      Real.log_div (ha i hi).ne' hA'.ne'
    rw [hlog] at h
    have hmul : p i * (q i / p i - 1) = q i - p i := by
      field_simp
    rw [hmul] at h
    convert h using 1; ring
  have hh := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, hQ, hP, sub_self] at hh
  have heq :
      (∑ i ∈ s, p i * (Real.log (a i) - Real.log (p i) - Real.log A)) =
      (∑ i ∈ s, p i * (Real.log (a i) - Real.log (p i))) - Real.log A := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib (fun i => p i * Real.log (a i) - p i * Real.log (p i)) (fun i => p i * Real.log A), ← Finset.sum_mul, hP, one_mul]
  rw [heq] at hh
  exact sub_nonpos.mp hh

theorem weighted_log_max
    {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (B : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ha : ∀ i ∈ s, 0 < a i)
    (hP : ∑ i ∈ s, p i = 1) (hB : ∀ i ∈ s, a i ≤ B) :
    (∑ i ∈ s, p i * Real.log (a i)) ≤ Real.log B := by
  calc
    _ ≤ ∑ i ∈ s, p i * Real.log B :=
      Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (Real.log_le_log (ha i hi) (hB i hi)) (hp i hi))
    _ = _ := by rw [← Finset.sum_mul, hP, one_mul]

#print axioms weighted_log_sum
#print axioms weighted_log_max
end AmbiguityRational
