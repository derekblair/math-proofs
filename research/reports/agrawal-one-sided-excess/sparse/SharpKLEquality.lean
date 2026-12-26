import SharpKLGlobalSmallTilt

namespace SharpKL
open Real
open scoped BigOperators

private theorem only_endpoint_sum {n : Nat} {p a : ℝ}
    (h : (n:ℝ)-1 ≤ (n:ℝ)*p) :
    (∑ k ∈ Finset.range (n+1), fittedMass n k*gatedKernel n k p a)
      = fittedMass n n*gatedKernel n n p a := by
  rw [Finset.sum_range_succ]
  have hz : (∑ k ∈ Finset.range n, fittedMass n k*gatedKernel n k p a)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hR : (k:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt hk'
    have hn : (k:ℝ)≤(n:ℝ)*p := by linarith only [h,hR]
    simp [gatedKernel,not_lt.mpr hn]
  rw [hz,zero_add]

theorem one_trial_sharp {p a : ℝ} (hp : 0<p) (hp' : p<1)
    (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment 1 p) (1-a) ≤ 2/exp 1 := by
  rw [(signedMoment_hasDerivAt 1 p (1-a)).deriv, original_to_fitted (by decide : 0<1) hp hp',
    only_endpoint_sum (by simp; linarith)]
  have hS : sqrt a ≤ 1 := by simpa using Real.sqrt_le_sqrt ha'
  have hK : gatedKernel 1 1 p a ≤ exp (-1) := by
    unfold gatedKernel
    split
    · exact kernel_peak _
    · positivity
  simp only [fittedMass, Nat.choose_self, Nat.sub_self, Nat.cast_one, Nat.cast_zero,
    div_one, one_pow, pow_zero, one_mul]
  calc
    _ ≤ 2*sqrt a*exp (-1) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ 2*1*exp (-1) := mul_le_mul_of_nonneg_right (by linarith only [hS]) (by positivity)
    _ = 2/exp 1 := by rw [mul_one,exp_neg,div_eq_mul_inv]

theorem derivative_sharp_attained_for_every_order {n : ℕ} (hn : 0<n) :
    2*deriv (signedMoment n (exp (-(1/(n:ℝ))))) 0 = 2/exp 1 := by
  let p : ℝ := exp (-(1/(n:ℝ)))
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hneg : -(1/(n:ℝ))<0 := neg_neg_of_pos (by positivity)
  have hp : 0<p := exp_pos _
  have hp' : p<1 := exp_lt_one_iff.mpr hneg
  have hmul : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp [hnR.ne']
  have hz := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hneg.ne) hnR
  have hS : (n:ℝ)-1≤(n:ℝ)*p := by
    change (n:ℝ)*(-(1/(n:ℝ))+1) < (n:ℝ)*p at hz
    rw [mul_add,mul_neg,hmul,mul_one] at hz
    linarith only [hz]
  have hActive : (n:ℝ)*p < (n:ℝ) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hp' hnR
  have hScore : binScore n n p=1 := by
    simp only [binScore,scoreFun,Nat.sub_self,Nat.cast_zero,div_self hnR.ne',
      log_one,mul_zero,zero_mul,zero_add,zero_sub]
    unfold p
    rw [Real.log_exp,mul_neg,hmul,neg_neg,sub_zero]
  have hFit : fittedMass n n=1 := by simp [fittedMass,hnR.ne']
  change 2*deriv (signedMoment n p) 0 = _
  have h := original_to_fitted (a:=1) hn hp hp'
  simp only [sub_self, Real.sqrt_one, mul_one] at h
  rw [(signedMoment_hasDerivAt n p 0).deriv,h,only_endpoint_sum hS,hFit,one_mul]
  simp [gatedKernel,hActive,hScore,kernel,Real.exp_neg,div_eq_mul_inv]

#print axioms one_trial_sharp
#print axioms derivative_sharp_attained_for_every_order
end SharpKL
