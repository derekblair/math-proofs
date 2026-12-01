import SharpKLInwardSparsePrefix
import SharpKLInwardSparseFar

namespace SharpKL
open Real
open scoped BigOperators

/-- The sharp inward inequality holds for arbitrarily small positive expected
count, uniformly in large sample size and high sample tilt. -/
theorem inward_sparse_high_sample_tilt {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a)
    (hq : (n:ℝ)*p≤1/192) (hσ : 64≤a*(n:ℝ)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hn₀ : 0<n := by omega
  have ha₀ : 0<a := by
    rcases ha.eq_or_lt with he|hh
    · rw [←he,zero_mul] at hσ
      norm_num at hσ
    · exact hh
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv, original_to_fitted hn₀ hp hp']
  let m := n/32
  have hm : 32*m≤n := by dsimp [m]; omega
  have he : m+1+(n-m)=n+1 := by dsimp [m]; omega
  rw [←he,Finset.sum_range_add,mul_add]
  have h1 := inward_small_intensity_prefix hn₀ hm hp hp' ha₀ hq
  have h2 := inward_small_intensity_far hn hp hp' ha hq hσ
  have hC : (728/1000:ℝ)<2/exp 1 := by
    apply (lt_div_iff₀ (exp_pos _)).2
    linarith only [exp_one_lt_d9]
  change 2*sqrt a*(∑ k ∈ Finset.range (m+1), fittedMass n k*gatedKernel n k p a) +
      2*sqrt a*(∑ j ∈ Finset.range (n-m),
        fittedMass n (m+1+j)*gatedKernel n (m+1+j) p a) ≤ _
  linarith only [h1,h2,hC]

#print axioms inward_sparse_high_sample_tilt
end SharpKL
