import SharpKLInwardWedgeTree
import SharpKLInwardSparseHigh
import SharpKLInwardMidpoint
import SharpKLInwardOrderNearHalf

namespace SharpKL
open Real Set
open scoped BigOperators
set_option maxRecDepth 15000

theorem inward_wedge_sharp {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp₁ : p<1) (ha : a∈Icc (0:ℝ) 1)
    (hq : (n:ℝ)*p∈Icc (1/192) (8/3)) (haq : (3/8)*((n:ℝ)*p)≤a) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hN : 0<n := by omega
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv,original_to_fitted hN hp hp₁]
  have hL : 768+(n+1-768)=n+1 := by omega
  rw [←hL, Finset.sum_range_add,mul_add]
  have hP := inward_wedge_prefix hn hp hp₁ ha hq haq
  have hT := inward_wedge_tail hn hp hp₁ ha hq haq
  change 2*sqrt a*(∑ j ∈ Finset.range 768, fittedMass n j*gatedKernel n j p a) +
    2*sqrt a*(∑ j ∈ Finset.range (n+1-768),
       fittedMass n (768+j)*gatedKernel n (768+j) p a)≤_
  have hC : (73/100:ℝ)<2/exp 1 := by
    apply (lt_div_iff₀ (exp_pos _)).2
    linarith only [exp_one_lt_d9]
  linarith only [hP,hT,hC]

/-- For all probabilities in the inward half, the sharp inequality
holds once the sample-scaled tilt reaches 64. -/
theorem inward_order_high_all {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp₁ : p≤1/2) (ha : a∈Icc (0:ℝ) 1)
    (hσ : 64≤a*(n:ℝ)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hn₀ : 0<n := by omega
  have hp' : p<1 := by linarith only [hp₁]
  by_cases hP : p≤1/4
  · by_cases hM : (8/3)*a≤(n:ℝ)*p
    · exact inward_midpoint_sharp hn hp hP ha.1 hσ hM
    by_cases hq : (n:ℝ)*p≤1/192
    · exact inward_sparse_high_sample_tilt hn hp hp' ha.1 hq hσ
    have hU : (n:ℝ)*p≤8/3 := by linarith only [le_of_not_ge hM,ha.2]
    have hW : (3/8)*((n:ℝ)*p)≤a := by linarith only [le_of_not_ge hM]
    exact inward_wedge_sharp hn hp hp' ha ⟨le_of_not_ge hq,hU⟩ hW
  · exact inward_order_near_half hn ⟨le_of_not_ge hP,hp₁⟩ ha

#print axioms inward_wedge_sharp
#print axioms inward_order_high_all
end SharpKL
