import SharpKLInwardTinyCentralLow

namespace SharpKL
open Real Set
open scoped BigOperators

noncomputable def inwardTinyMiddle (n : ℕ) (p a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1),
    if n/2^48<k ∧ 2*k≤n then fittedMass n k*gatedKernel n k p a else 0

theorem sqrt_tiny_probability {p : ℝ} (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ)) :
    sqrt p≤(1:ℝ)/2^48 := by
  apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
  rw [←pow_two,sq_sqrt hp.le]
  norm_num at hp' ⊢
  exact hp'

theorem inward_tinyP_index_rate {n k : ℕ} (hn : 0<n) (hkₙ : k≤n)
    (hk : n/2^48<k) {p : ℝ} (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ)) :
    23*((k:ℝ)/(n:ℝ))≤unitUpperKL p ((k:ℝ)/(n:ℝ)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hk' : n<2^48*k := by
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (by decide : (0:ℕ)<2^48)).1 hk
  have hkR : (n:ℝ)≤2^48*(k:ℝ) := by exact_mod_cast hk'.le
  have hR : (1:ℝ)/2^48≤(k:ℝ)/(n:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hnR).2
    simpa only [one_mul,mul_comm (k:ℝ)] using hkR
  exact inward_tinyP_gate_linear hp hp' ⟨(sqrt_tiny_probability hp hp').trans hR,
    (div_le_one hnR).2 (by exact_mod_cast hkₙ)⟩

private theorem inward_tiny_middle_scalar {a : ℝ} (ha : 0<a) :
    2*sqrt a*((2*exp (-1))/sqrt π*sqrt (π/(23*a/2)))≤45/100 := by
  have hE : exp (-1:ℝ)≤1000/2718 := by
    rw [exp_neg,show (1000/2718:ℝ)=(2718/1000)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith only [exp_one_gt_d9])
  have hp := pi_pos
  apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
  simp only [←pow_two,mul_pow,div_pow,sq_sqrt ha.le,sq_sqrt hp.le,
    sq_sqrt (by positivity : (0:ℝ)≤π/(23*a/2))]
  have hEq : (2:ℝ)^2*a*((2^2*exp (-1)^2/π)*(π/(23*a/2))) =
      (32/23)*exp (-1)^2 := by field_simp [ha.ne',hp.ne'] <;> ring
  rw [hEq]
  have h' := pow_le_pow_left₀ (exp_pos (-1:ℝ)).le hE 2
  exact (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ)≤32/23)).trans (by norm_num)

theorem inward_tiny_central_middle {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ)) (ha : 0<a) :
    2*sqrt a*inwardTinyMiddle n p a≤45/100 := by
  let b := 23*a/2
  let C := (2*exp (-1))/sqrt π
  have hb : 0<b := by dsimp [b]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hs : inwardTinyMiddle n p a≤C*sqrt (π/b) := by
    unfold inwardTinyMiddle
    rw [Finset.sum_range_succ']
    simp only [Nat.not_lt_zero,false_and,ite_false,zero_add,add_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_left (gaussian_discrete_sum_le hb n) hC)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    let k := j+1
    change (if n/2^48<k ∧ 2*k≤n then fittedMass n k*gatedKernel n k p a else 0)≤
      C*(1/sqrt (k:ℝ)*exp (-b*(k:ℝ)))
    split
    · rename_i H
      have hk : 0<k := by dsimp [k]; omega
      have hkn : k≤n := by omega
      have hRate := inward_tinyP_index_rate hn hkn H.1 hp hp'
      have hσ := mul_le_mul_of_nonneg_left hRate (show 0≤a*(n:ℝ) by positivity)
      have hEq : (a*(n:ℝ))*(23*((k:ℝ)/(n:ℝ)))=23*a*(k:ℝ) := by field_simp [hnR.ne']
      rw [hEq] at hσ
      have hG : gatedKernel n k p a≤(2*exp (-1))*exp (-b*(k:ℝ)) := by
        rw [gatedKernel_to_continuum hn hkn]
        apply (kernel_le_exp_half _).trans
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
        dsimp [b]
        linarith only [hσ]
      have hF := fitted_mass_half_pi hk H.2
      have hF0 : 0≤fittedMass n k := by unfold fittedMass; positivity
      have hM := mul_le_mul hG hF hF0 (show 0≤(2*exp (-1))*exp (-b*(k:ℝ)) by positivity)
      have hM' : fittedMass n k*gatedKernel n k p a ≤
          ((2*exp (-1))*exp (-b*(k:ℝ)))*((1:ℝ)/(sqrt π*sqrt (k:ℝ))) := by
        simpa only [mul_comm (gatedKernel n k p a)] using hM
      apply hM'.trans_eq
      dsimp [C]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    · positivity
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (inward_tiny_middle_scalar ha)

#print axioms inward_tiny_central_middle
end SharpKL
