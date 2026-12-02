import Mathlib

namespace Vi6PairMajority

theorem ratio_separates
    (a b c d x y : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (hprod : a*c ≤ b*d)
    (hx : 0 < x → b*x ≤ a*(-y))
    (hy : 0 < y → d*y ≤ c*(-x))
    (horth : x ≤ 0 ∨ y ≤ 0) :
    b*x + a*y ≤ 0 := by
  by_cases px : 0 < x
  · linarith [hx px]
  · have nx : x ≤ 0 := le_of_not_gt px
    by_cases py : 0 < y
    · have h1 := mul_le_mul_of_nonneg_left (hy py) ha
      have h2 := mul_le_mul_of_nonneg_right hprod (neg_nonneg.mpr nx)
      have h3 : d * (b*x + a*y) ≤ 0 := by nlinarith
      exact nonpos_of_mul_nonpos_right h3 hd
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb nx)
          (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt py))

theorem no_strict_pair_for_mixture {ι : Type*} (S : Finset ι)
    (x y w : ι → ℚ) (a b : ℚ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∀ i ∈ S, b*x i + a*y i ≤ 0) :
      ¬ ((0 < ∑ i ∈ S, w i * x i) ∧ (0 < ∑ i ∈ S, w i * y i)) := by
  intro ⟨hx,hy⟩
  have hx' := mul_nonneg hb hx.le
  have hy' := mul_pos ha hy
  have htot : (∑ i ∈ S, w i * (b*x i + a*y i)) ≤ 0 :=
    Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hs i hi)
  have heq :
      (∑ i ∈ S, w i * (b*x i + a*y i)) =
      b*(∑ i ∈ S, w i * x i) + a*(∑ i ∈ S, w i * y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq] at htot
  linarith

#print axioms ratio_separates
#print axioms no_strict_pair_for_mixture
end Vi6PairMajority
