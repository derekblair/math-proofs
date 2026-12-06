import SharpKLInwardTinyCentralFar
import SharpKLTinyGaussian
import SharpKLTinyTail

namespace SharpKL
open Real Set
open scoped BigOperators
set_option maxRecDepth 15000

/-- The small-count piece on the deterministic cutoff floor(n/2^48).
The zero atom is absent from the upper signed derivative. -/
theorem inward_tiny_central_low {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (ha : 0≤a) (hσ : a*(n:ℝ)≤64) :
    2*sqrt a*(∑ k ∈ Finset.range (n/2^48+1), fittedMass n k*gatedKernel n k p a)≤1/1000 := by
  let m := n/2^48
  have hM : 2*m≤n := by dsimp [m]; omega
  have hM' : (2:ℝ)^48*(m:ℝ)≤n := by
    exact_mod_cast (show 2^48*m≤n from (mul_comm (2^48) m) ▸ Nat.div_mul_le_self n (2^48))
  have hm : (m:ℝ)≤(n:ℝ)/2^48 := by
    apply (le_div_iff₀ (by positivity)).2
    simpa only [mul_comm] using hM'
  have hProd : a*(m:ℝ)≤(64:ℝ)/2^48 := by
    have h := mul_le_mul_of_nonneg_left hm ha
    have h' := div_le_div_of_nonneg_right hσ (by positivity : (0:ℝ)≤2^48)
    rw [←mul_div_assoc] at h
    exact h.trans h'
  have hS : sqrt a*sqrt (m:ℝ)≤(8:ℝ)/2^24 := by
    rw [←Real.sqrt_mul ha]
    have hr := sqrt_le_sqrt hProd
    apply hr.trans
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    rw [←pow_two (sqrt _),sq_sqrt (by norm_num : (0:ℝ)≤64/2^48)]
    norm_num
  have hG : gatedKernel n 0 p a=0 := by
    unfold gatedKernel
    simp only [Nat.cast_zero,not_lt.mpr (show 0≤(n:ℝ)*p by positivity),ite_false]
  change 2*sqrt a*(∑ k ∈ Finset.range (m+1), fittedMass n k*gatedKernel n k p a)≤_
  rw [Finset.sum_range_succ',hG,mul_zero,add_zero]
  have hT : (∑ j ∈ Finset.range m, fittedMass n (j+1)*gatedKernel n (j+1) p a)≤
      (exp (-1)/sqrt π)*(∑ j ∈ Finset.range m, (1:ℝ)/sqrt (((j+1):ℕ):ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hF := fitted_mass_half_pi (by omega : 0<j+1) (by omega : 2*(j+1)≤n)
    have hK : gatedKernel n (j+1) p a≤exp (-1) := by
      unfold gatedKernel
      split
      · exact kernel_peak _
      · exact (exp_pos _).le
    have hF0 : 0≤fittedMass n (j+1) := by unfold fittedMass; positivity
    have h := mul_le_mul hK hF hF0 (exp_pos _).le
    simpa only [div_eq_mul_inv,mul_one,one_mul,mul_inv,mul_assoc,
      mul_comm (gatedKernel n (j+1) p a)] using h
  have he : exp (-1:ℝ)/sqrt π≤1 := by
    apply (div_le_one (sqrt_pos.mpr pi_pos)).2
    apply (exp_le_one_iff.mpr (by norm_num)).trans
    simpa only [sqrt_one] using sqrt_le_sqrt (show (1:ℝ)≤π by linarith only [pi_gt_three])
  calc
    _ ≤ (2*sqrt a)*((exp (-1)/sqrt π)*(∑ j ∈ Finset.range m, (1:ℝ)/sqrt (((j+1):ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ (2*sqrt a)*(1*(2*sqrt (m:ℝ))) := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul he (sum_inv_sqrt_le m) (by positivity) (by norm_num)) (by positivity)
    _ = 4*(sqrt a*sqrt (m:ℝ)) := by ring
    _ ≤ 1/1000 := by linarith only [hS]

#print axioms inward_tiny_central_low
end SharpKL
