import SharpKLInwardSparseScore

namespace SharpKL
open Real Set
open scoped BigOperators

private theorem fitted_mass_thin_pi {n k : ℕ} (hk : 0<k) (hkn : 32*k≤n) :
    fittedMass n k ≤ (1:ℝ)/(sqrt ((31/16)*π)*sqrt (k:ℝ)) := by
  let l := n-k
  have he : k+l=n := by dsimp [l]; omega
  have hl : 0<l := by dsimp [l]; omega
  have hnl : 31*n≤32*l := by dsimp [l]; omega
  have hs := fitted_stirling_mul hk hl
  rw [he] at hs
  have hR : (31:ℝ)*(n:ℝ)≤32*(l:ℝ) := by exact_mod_cast hnl
  have hL : (0:ℝ)<l := by exact_mod_cast hl
  have hK : (0:ℝ)<k := by exact_mod_cast hk
  have hC : 0<sqrt ((31/16:ℝ)*π) := by positivity
  have hE : 0<sqrt 2*sqrt (2*(l:ℝ))*sqrt π := by positivity
  have hh : sqrt ((31/16:ℝ)*π)*sqrt (2*(n:ℝ))≤sqrt 2*sqrt (2*(l:ℝ))*sqrt π := by
    apply nonneg_le_nonneg_of_sq_le_sq hE.le
    simp only [←pow_two,mul_pow,sq_sqrt (by positivity : (0:ℝ)≤31/16*π),
      sq_sqrt (by positivity : (0:ℝ)≤2*(n:ℝ)),
      sq_sqrt (by positivity : (0:ℝ)≤2*(l:ℝ)),sq_sqrt (by norm_num : (0:ℝ)≤2),
      sq_sqrt pi_pos.le]
    have h := mul_le_mul_of_nonneg_right hR pi_pos.le
    nlinarith only [h]
  apply (le_div_iff₀ (show 0<sqrt ((31/16:ℝ)*π)*sqrt (k:ℝ) by positivity)).2
  apply le_of_mul_le_mul_right _ hE
  calc
    _ = (sqrt ((31/16:ℝ)*π))*(fittedMass n k*(sqrt (2*(k:ℝ))*sqrt (2*(l:ℝ)))*sqrt π) := by
      rw [show sqrt (2*(k:ℝ))=sqrt 2*sqrt (k:ℝ) from Real.sqrt_mul (by norm_num) _]
      ring
    _ ≤ sqrt ((31/16:ℝ)*π)*sqrt (2*(n:ℝ)) := mul_le_mul_of_nonneg_left hs hC.le
    _ ≤ _ := by simpa only [one_mul] using hh

private theorem small_intensity_thin_budget {a : ℝ} (ha : 0<a) :
    2*sqrt a*((2*exp (-1))/sqrt ((31/16:ℝ)*π)*sqrt (π/((17/4)*a/2))) ≤ 726/1000 := by
  have hPi := pi_pos
  have hE : (2718/1000:ℝ)≤exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hAbs : (4:ℝ)/(exp 1*sqrt ((31/32)*(17/4))) ≤ 726/1000 := by
    apply (div_le_iff₀ (by positivity)).2
    have hC : (4:ℝ)≤(726/1000)*(2718/1000)*sqrt ((31/32)*(17/4)) := by
      apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
      simp only [←pow_two,mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤(31/32)*(17/4))]
      norm_num
    have hD := mul_le_mul_of_nonneg_right hE (by positivity :
      0≤(726/1000:ℝ)*sqrt ((31/32)*(17/4)))
    nlinarith only [hC,hD]
  refine (le_of_eq ?_).trans hAbs
  have hL : (0:ℝ)≤2*sqrt a*((2*exp (-1))/sqrt ((31/16:ℝ)*π)*sqrt (π/((17/4)*a/2))) := by positivity
  have hR : (0:ℝ)≤(4:ℝ)/(exp 1*sqrt ((31/32)*(17/4))) := by positivity
  apply le_antisymm <;> apply nonneg_le_nonneg_of_sq_le_sq (by assumption)
  all_goals
    simp only [←pow_two,mul_pow,div_pow,exp_neg,inv_pow,sq_sqrt ha.le,
      sq_sqrt (by positivity : (0:ℝ)≤31/16*π),
      sq_sqrt (by positivity : (0:ℝ)≤π/((17/4)*a/2)),
      sq_sqrt (by norm_num : (0:ℝ)≤(31/32)*(17/4))]
    apply le_of_eq
    field_simp [ha.ne',hPi.ne',(exp_pos (1:ℝ)).ne']
    <;> ring

theorem inward_small_intensity_prefix {n m : ℕ} (hn : 0<n) (hm : 32*m≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0<a) (hq : (n:ℝ)*p≤1/192) :
    2*sqrt a*(∑ k ∈ Finset.range (m+1), fittedMass n k*gatedKernel n k p a) ≤ 726/1000 := by
  let b := (17/4)*a/2
  let C := (2*exp (-1))/sqrt ((31/16:ℝ)*π)
  have hb : 0<b := by dsimp [b]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have h0 : gatedKernel n 0 p a=0 := by
    unfold gatedKernel
    simp only [Nat.cast_zero, not_lt.mpr (show 0≤(n:ℝ)*p by positivity),ite_false]
  have hs : (∑ k ∈ Finset.range (m+1), fittedMass n k*gatedKernel n k p a) ≤
      C * sqrt (π/b) := by
    rw [Finset.sum_range_succ',h0,mul_zero,add_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_left (gaussian_discrete_sum_le hb m) hC)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    let k := j+1
    have hj' := Finset.mem_range.mp hj
    have hk : 0<k := by dsimp [k]; omega
    have h2k : 32*k≤n := by dsimp [k]; omega
    have hkn : k≤n := by omega
    change fittedMass n k*gatedKernel n k p a ≤ C*(1/sqrt (k:ℝ)*exp (-b*(k:ℝ)))
    have hGate : gatedKernel n k p a≤(2*exp (-1))*exp (-b*(k:ℝ)) := by
      unfold gatedKernel
      split
      · apply (kernel_le_exp_half _).trans
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
        have hz := mul_le_mul_of_nonneg_left (inward_small_intensity_score_prefix hn hk hkn hp hp' hq) ha.le
        dsimp [b]
        linarith only [hz]
      · positivity
    have hF := fitted_mass_thin_pi hk h2k
    have hf0 : 0≤fittedMass n k := by unfold fittedMass; positivity
    apply (mul_le_mul hF hGate (by
      unfold gatedKernel kernel; split
      · exact mul_nonneg (mul_nonneg ha.le
          (by linarith only [inward_small_intensity_score_prefix hn hk hkn hp hp' hq,
            Nat.cast_nonneg (α:=ℝ) k])) (exp_pos _).le
      · exact le_rfl) (by positivity)).trans
    dsimp [C]
    have hkR : (0:ℝ)<k := by exact_mod_cast hk
    have hkRoot : 0<sqrt (k:ℝ) := by positivity
    have hpiRoot : 0<sqrt ((31/16:ℝ)*π) := by positivity
    apply le_of_eq
    field_simp [hkRoot.ne',hpiRoot.ne'] <;> ring
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (small_intensity_thin_budget ha)

#print axioms inward_small_intensity_prefix
end SharpKL
