import SharpKLTinyGaussian
import SharpKLTinyTail
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SharpKL
open Real
open scoped BigOperators

private theorem fitted_prefix_tail_bound {n m : ℕ} (hn : 0<n) (hm : 2*m≤n) :
    (∑ k ∈ Finset.range (m+1), fittedMass n k) ≤ 1+(9/11:ℝ)*sqrt (n:ℝ) := by
  rw [Finset.sum_range_succ']
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have h0 : fittedMass n 0=1 := by simp [fittedMass,hnR.ne']
  rw [h0]
  have hpi : 0<sqrt π := by positivity
  have hs : (∑ j ∈ Finset.range m, fittedMass n (j+1))≤
      (∑ j ∈ Finset.range m, (1:ℝ)/sqrt (((j+1):ℕ):ℝ))/sqrt π := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [div_div,mul_comm (sqrt (((j+1):ℕ):ℝ))]
    exact fitted_mass_half_pi (by omega) (by omega)
  have hcast : (2:ℝ)*(m:ℝ)≤n := by exact_mod_cast hm
  have hr := sqrt_le_sqrt hcast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at hr
  have hc : sqrt 2 ≤ (9/11:ℝ)*sqrt π := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    have h1 : sqrt 2*sqrt 2=2 := by rw [←pow_two,sq_sqrt (by norm_num)]
    have h2 : sqrt π*sqrt π=π := by rw [←pow_two,sq_sqrt Real.pi_pos.le]
    nlinarith only [h1,h2,Real.pi_gt_three]
  have htop : 2*sqrt (m:ℝ)/sqrt π ≤ (9/11:ℝ)*sqrt (n:ℝ) := by
    apply (div_le_iff₀ hpi).2
    have hd := mul_le_mul_of_nonneg_right hc (sqrt_nonneg (m:ℝ))
    have hh := mul_le_mul_of_nonneg_left hr (show 0≤(9/11:ℝ)*sqrt π by positivity)
    have he : sqrt 2*sqrt 2=2 := by rw [←pow_two,sq_sqrt (by norm_num)]
    calc
      _ = sqrt 2*(sqrt 2*sqrt (m:ℝ)) := by rw [←mul_assoc,he]
      _ ≤ (9/11:ℝ)*sqrt π*(sqrt 2*sqrt (m:ℝ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (9/11:ℝ)*sqrt π*sqrt (n:ℝ) := hh
      _ = _ := by ring
  linarith only [hs.trans ((div_le_div_of_nonneg_right (sum_inv_sqrt_le m) hpi.le).trans htop)]

private theorem first_half_budget {a : ℝ} (ha : 0<a) :
    4*sqrt a*sqrt (π/(33*a/2)) ≤ sqrt π := by
  apply nonneg_le_nonneg_of_sq_le_sq (sqrt_nonneg _)
  simp only [←pow_two,mul_pow,sq_sqrt ha.le,sq_sqrt Real.pi_pos.le,
    sq_sqrt (show 0≤π/(33*a/2) by positivity)]
  have he : (4:ℝ)^2*a*(π/(33*a/2)) = 32*π/33 := by field_simp [ha.ne']; ring
  rw [he]
  linarith [Real.pi_pos]

private theorem second_half_budget :
    2*((3/2:ℝ)*sqrt (3/2)*exp (-(3/2)))*(20/11)
      ≤ exp (-1)*sqrt (33/2) := by
  have hE : exp (-(1/2:ℝ)) ≤ 607/1000 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    rw [←exp_add,show -(1/2:ℝ)+ -(1/2) = -1 by norm_num,exp_neg]
    apply (inv_le_iff_one_le_mul₀ (exp_pos _)).2
    nlinarith only [exp_one_gt_d9]
  have hR : (3:ℝ)*sqrt (3/2)≤147/40 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤3/2)
    nlinarith only [h]
  have hS : (147/40:ℝ)*(607/1000)*(20/11)≤sqrt (33/2) := by
    apply nonneg_le_nonneg_of_sq_le_sq (sqrt_nonneg _)
    rw [←pow_two (sqrt _),sq_sqrt (by norm_num : (0:ℝ)≤33/2)]
    norm_num
  have hh := (mul_le_mul hR hE (exp_pos _).le (by norm_num : (0:ℝ)≤147/40))
  apply le_trans _ (mul_le_mul_of_nonneg_left hS (exp_pos _).le)
  have hx := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ)≤20/11)) (exp_pos (-1)).le
  rw [show -(3/2:ℝ)= -1+ -(1/2) by norm_num,exp_add]
  convert hx using 1 <;> ring

private theorem tiny_first_half {n m : ℕ} (hn : 0<n) (hm : 2*m≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0<a) (hq : (n:ℝ)*p≤exp (-34)) :
    2*sqrt a*(∑ k ∈ Finset.range (m+1), fittedMass n k*gatedKernel n k p a) ≤ exp (-1) := by
  let b := 33*a/2
  let C := (2*exp (-1))/sqrt π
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
    have h2k : 2*k≤n := by dsimp [k]; omega
    have hkn : k≤n := by omega
    change fittedMass n k*gatedKernel n k p a ≤ C*(1/sqrt (k:ℝ)*exp (-b*(k:ℝ)))
    have hGate : gatedKernel n k p a≤(2*exp (-1))*exp (-b*(k:ℝ)) := by
      unfold gatedKernel
      split
      · apply (kernel_le_exp_half _).trans
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
        have hz := mul_le_mul_of_nonneg_left (tiny_intensity_score_33 hn hk hkn hp hp' hq) ha.le
        dsimp [b]
        linarith only [hz]
      · positivity
    have hF := fitted_mass_half_pi hk h2k
    have hf0 : 0≤fittedMass n k := by unfold fittedMass; positivity
    apply (mul_le_mul hF hGate (by
      unfold gatedKernel kernel; split
      · exact mul_nonneg (mul_nonneg ha.le
          (by linarith only [tiny_intensity_score_33 hn hk hkn hp hp' hq,
            Nat.cast_nonneg (α:=ℝ) k])) (exp_pos _).le
      · exact le_rfl) (by positivity)).trans
    dsimp [C]
    have hkR : (0:ℝ)<k := by exact_mod_cast hk
    have hkRoot : 0<sqrt (k:ℝ) := by positivity
    have hpiRoot : 0<sqrt π := by positivity
    apply le_of_eq
    field_simp [hkRoot.ne',hpiRoot.ne'] <;> ring
  have hpR : 0<sqrt π := by positivity
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  apply le_of_mul_le_mul_right _ hpR
  have hB := mul_le_mul_of_nonneg_right (first_half_budget ha) (exp_pos (-1)).le
  convert (show (4*sqrt a*sqrt (π/b))*exp (-1) ≤ sqrt π*exp (-1) from hB) using 1
  · dsimp [C]
    field_simp [hpR.ne'] <;> ring
  · ring

private theorem tiny_second_half {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0<a) (hq : (n:ℝ)*p≤exp (-34)) :
    2*sqrt a*(∑ j ∈ Finset.range (n-n/2),
      fittedMass n (n/2+1+j)*gatedKernel n (n/2+1+j) p a) ≤ exp (-1) := by
  let m := n/2
  let P := (3/2:ℝ)*sqrt (3/2)*exp (-(3/2))
  let Q := sqrt (33/2:ℝ)*sqrt (n:ℝ)
  have hnR0 : (0:ℝ)<n := by exact_mod_cast hn
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hP : 0≤P := by dsimp [P]; positivity
  have hMid : 2*m≤n := by dsimp [m]; omega
  have hRef : (∑ j ∈ Finset.range (n-m), fittedMass n (m+1+j)) =
      ∑ j ∈ Finset.range (n-m), fittedMass n j := by
    rw [←Finset.sum_range_reflect (fun j => fittedMass n (m+1+j)) (n-m)]
    apply Finset.sum_congr rfl
    intro j hj
    have hJ := Finset.mem_range.mp hj
    rw [show m+1+(n-m-1-j)=n-j by omega]
    have hjn : j≤n := by omega
    unfold fittedMass
    rw [Nat.choose_symm hjn, show n-(n-j)=j by omega]
    ring
  have hs : (∑ j ∈ Finset.range (n-m), fittedMass n (m+1+j)) ≤ (20/11:ℝ)*sqrt (n:ℝ) := by
    rw [hRef]
    have hb : (∑ j ∈ Finset.range (n-m), fittedMass n j) ≤
        ∑ j ∈ Finset.range (m+1), fittedMass n j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (by dsimp [m]; omega)
      · intro j _ _
        unfold fittedMass
        positivity
    have hnR : (1:ℝ)≤n := by exact_mod_cast hn
    have hroot : (1:ℝ)≤sqrt (n:ℝ) := by simpa using sqrt_le_sqrt hnR
    linarith only [hb.trans (fitted_prefix_tail_bound hn hMid),hroot]
  have hPoint (j : ℕ) (hj : j<n-m) : sqrt a*gatedKernel n (m+1+j) p a ≤ P/Q := by
    let k := m+1+j
    have hk : 0<k := by dsimp [k]; omega
    have hkn : k≤n := by dsimp [k]; omega
    have h2 : n≤2*k := by dsimp [k,m]; omega
    have h2R : (n:ℝ)≤2*(k:ℝ) := by exact_mod_cast h2
    change sqrt a*gatedKernel n k p a ≤ P/Q
    unfold gatedKernel
    split
    · let z := a*binScore n k p
      have hZ : (33/2:ℝ)*a*(n:ℝ)≤z := by
        have h := mul_le_mul_of_nonneg_left (tiny_intensity_score_33 hn hk hkn hp hp' hq) ha.le
        have h' := mul_le_mul_of_nonneg_left h2R (show 0≤(33/2:ℝ)*a by positivity)
        dsimp [z]
        linarith only [h,h']
      have hz0 : 0≤z := (by positivity : 0≤(33/2:ℝ)*a*(n:ℝ)).trans hZ
      have hRoot : sqrt a*Q≤sqrt z := by
        apply nonneg_le_nonneg_of_sq_le_sq (sqrt_nonneg _)
        dsimp [Q]
        simp only [←pow_two,mul_pow,sq_sqrt ha.le,sq_sqrt hz0,
          sq_sqrt (by norm_num : (0:ℝ)≤33/2),sq_sqrt (Nat.cast_nonneg n)]
        linarith only [hZ]
      have hzKer : 0≤kernel z := by unfold kernel; positivity
      apply (le_div_iff₀ hQ).2
      change sqrt a*kernel z*Q ≤ P
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right hRoot hzKer).trans (sqrt_mul_kernel_peak hz0)
    · rw [mul_zero]
      exact div_nonneg hP hQ.le
  change 2*sqrt a*(∑ j ∈ Finset.range (n-m),
    fittedMass n (m+1+j)*gatedKernel n (m+1+j) p a) ≤ exp (-1)
  have hsum :
      sqrt a*(∑ j ∈ Finset.range (n-m), fittedMass n (m+1+j)*gatedKernel n (m+1+j) p a)
        ≤ (∑ j ∈ Finset.range (n-m), fittedMass n (m+1+j))*(P/Q) := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hPoint j (Finset.mem_range.mp hj))
      (by unfold fittedMass; positivity)
  have hBound := mul_le_mul_of_nonneg_right hs (div_nonneg hP hQ.le)
  have hN : 0<sqrt (n:ℝ) := by positivity
  have hScale : 0<sqrt (33/2:ℝ) := by positivity
  calc
    _ ≤ 2*((20/11:ℝ)*sqrt (n:ℝ)*(P/Q)) := by linarith only [hsum.trans hBound]
    _ ≤ exp (-1) := by
      apply le_of_mul_le_mul_right _ hScale
      have hb : 2*P*(20/11:ℝ) ≤ exp (-1)*sqrt (33/2) := second_half_budget
      convert hb using 1
      · dsimp [Q]
        field_simp [hScale.ne',hN.ne']

theorem derivative_tiny_intensity_inward {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a) (hq : (n:ℝ)*p≤exp (-34)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  rcases ha.eq_or_lt with rfl|ha'
  · simp
    positivity
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv, original_to_fitted hn hp hp']
  let m := n/2
  have hm : 2*m≤n := by dsimp [m]; omega
  have he : m+1+(n-m)=n+1 := by dsimp [m]; omega
  rw [←he,Finset.sum_range_add,mul_add]
  have h1 := tiny_first_half hn hm hp hp' ha' hq
  have h2 := tiny_second_half hn hp hp' ha' hq
  change 2*sqrt a*(∑ k ∈ Finset.range (m+1), fittedMass n k*gatedKernel n k p a) +
      2*sqrt a*(∑ j ∈ Finset.range (n-m),
        fittedMass n (m+1+j)*gatedKernel n (m+1+j) p a) ≤ _
  rw [div_eq_mul_inv,←exp_neg]
  linarith only [h1,h2]

#print axioms derivative_tiny_intensity_inward
end SharpKL
