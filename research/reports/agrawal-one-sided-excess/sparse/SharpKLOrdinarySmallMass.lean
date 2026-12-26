import SharpKLOrdinaryExcessInterface
import SharpKLLeaf
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SharpKL
open Real Set
open scoped BigOperators

theorem ordinary_pair_numeric : (138620:ℝ)/100000 < 2*log 2 := by
  linarith only [log_two_gt_d9]

theorem ordinary_outward_plus_signed_numeric :
    (65053:ℝ)/100000+2/exp 1 < 2*log 2 := by
  have h : (2:ℝ)/exp 1 ≤ 735759/1000000 := by
    apply (div_le_iff₀ (exp_pos 1)).2
    linarith only [exp_one_gt_d9]
  linarith only [h, log_two_gt_d9]

private theorem log_ratio_16_9_lt : log ((16:ℝ)/9) < 577/1000 := by
  rw [show (16:ℝ)/9=(2:ℝ)^4/(3:ℝ)^2 by norm_num,
    Real.log_div (by positivity : (2:ℝ)^4≠0) (by positivity : (3:ℝ)^2≠0),
    Real.log_pow,Real.log_pow]
  linarith only [log_two_lt_d9,log_three_gt_d9]

theorem minority_no_success_ge_nine_sixteenths {n : ℕ} {p : ℝ}
    (_hp : 0≤p) (hp' : p≤1/2) (hB : (n:ℝ)*p≤7/16) :
    (9:ℝ)/16≤(1-p)^n := by
  have h := one_add_mul_le_pow (a := -p) (by linarith only [hp']) n
  rw [show 1+(-p)=1-p by ring] at h
  linarith only [h,hB]

theorem minority_no_success_ge_nine_sixteenths_of_two_le {n : ℕ} (hn : 2≤n) {p : ℝ}
    (_hp : 0≤p) (hp' : p≤1/2) (hB : (n:ℝ)*p≤1/2) :
    (9:ℝ)/16≤(1-p)^n := by
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have h := one_add_mul_self_le_rpow_one_add
    (s := -p) (p := (n:ℝ)/2) (by linarith only [hp']) (by linarith only [hnR])
  rw [show 1+(-p)=1-p by ring] at h
  have hl : (3:ℝ)/4≤(1-p)^((n:ℝ)/2) := by nlinarith only [h,hB]
  have hq : ((1-p)^((n:ℝ)/2))^2=(1-p)^n := by
    calc
      _ = ((1-p)^((n:ℝ)/2))^(2:ℝ) := by rw [Real.rpow_two]
      _ = (1-p)^(((n:ℝ)/2)*2) := by rw [Real.rpow_mul (by linarith only [hp'])]
      _ = (1-p)^n := by rw [show ((n:ℝ)/2)*2=(n:ℝ) by ring,Real.rpow_natCast]
  rw [←hq]
  nlinarith only [sq_nonneg ((1-p)^((n:ℝ)/2)-3/4),hl]

theorem outward_subunit_mass_single_atom {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (hB : (n:ℝ)*p<1) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) =
      2*sqrt a*kernel (a*(-(n:ℝ)*log (1-p))) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hq : 0<1-p := by linarith only [hp']
  have hq' : 1-p<1 := by linarith only [hp]
  rw [(signedMoment_hasDerivAt n (1-p) (1-a)).deriv,original_to_fitted hn hq hq']
  have hf : fittedMass n n=1 := by
    simp [fittedMass,div_self hnR.ne']
  have hk : (n:ℝ)*(1-p)<n := by
    nlinarith only [mul_pos hnR hp]
  rw [Finset.sum_eq_single n]
  · simp [hf,gatedKernel,hk,binScore,scoreFun,div_self hnR.ne']
  · intro k hk' he
    have hkn : k<n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')) he
    have hkr : (k:ℝ)+1≤n := by exact_mod_cast (show k+1≤n by omega)
    have hh : ¬(n:ℝ)*(1-p)<k := by nlinarith only [hkr,hB]
    simp [gatedKernel,hh]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

theorem outward_single_atom_log_two_room {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1)
    (hB : (n:ℝ)*p<1) (hP : (9:ℝ)/16≤(1-p)^n) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 65053/100000 := by
  rw [outward_subunit_mass_single_atom hn hp hp' hB]
  let x := -(n:ℝ)*log (1-p)
  have hq : 0<1-p := by linarith only [hp']
  have hX : 0≤x := mul_nonneg_of_nonpos_of_nonpos
    (by exact neg_nonpos.mpr (Nat.cast_nonneg _)) (log_nonpos hq.le (by linarith only [hp]))
  have hBounds := Real.log_le_log (show (0:ℝ)<9/16 by norm_num) hP
  rw [Real.log_pow,show (9:ℝ)/16=((16:ℝ)/9)⁻¹ by norm_num,Real.log_inv] at hBounds
  have hX' : x≤log ((16:ℝ)/9) := by dsimp [x]; linarith only [hBounds]
  have hAX : a*x≤log ((16:ℝ)/9) := by
    apply le_trans _ hX'
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha.2 hX
  have hK : kernel (a*x)≤kernel (log ((16:ℝ)/9)) :=
    kernel_mono (show a*x∈Iic (1:ℝ) from hAX.trans (log_ratio_16_9_lt.le.trans (by norm_num)))
      (show log ((16:ℝ)/9)∈Iic (1:ℝ) from log_ratio_16_9_lt.le.trans (by norm_num)) hAX
  have hNon : 0≤kernel (a*x) := mul_nonneg (mul_nonneg ha.1 hX) (exp_pos _).le
  have hA : sqrt a≤1 := by simpa using sqrt_le_sqrt ha.2
  change 2*sqrt a*kernel (a*x)≤_
  calc
    _ ≤ 2*kernel (a*x) := by
      simpa using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤2)) hNon
    _ ≤ 2*kernel (log ((16:ℝ)/9)) := mul_le_mul_of_nonneg_left hK (by norm_num)
    _ = (9/8)*log ((16:ℝ)/9) := by
      unfold kernel
      rw [exp_neg,exp_log (by norm_num : (0:ℝ)<16/9)]
      norm_num; ring
    _ ≤ _ := by linarith only [log_ratio_16_9_lt]

theorem ordinary_joint_cap_small_mass_given_inward {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1)
    (hB : (n:ℝ)*p≤7/16 ∨ (2≤n ∧ (n:ℝ)*p≤1/2))
    (hi : 2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1) :
    2*a*sqrt a*deriv (fullKLMoment n p) (1-a)≤2*log 2 := by
  rcases hB with h|⟨hN,h⟩
  · have ho := outward_single_atom_log_two_room hn hp hp' ha
      (by linarith only [h]) (minority_no_success_ge_nine_sixteenths hp.le hp' h)
    rw [fullMoment_normalized_derivative_add hn,lowerSignedMoment_reflect]
    linarith only [hi,ho,ordinary_outward_plus_signed_numeric]
  · have ho := outward_single_atom_log_two_room hn hp hp' ha
      (by linarith only [h]) (minority_no_success_ge_nine_sixteenths_of_two_le hN hp.le hp' h)
    rw [fullMoment_normalized_derivative_add hn,lowerSignedMoment_reflect]
    linarith only [hi,ho,ordinary_outward_plus_signed_numeric]

#print axioms ordinary_pair_numeric
#print axioms minority_no_success_ge_nine_sixteenths_of_two_le
#print axioms ordinary_joint_cap_small_mass_given_inward
end SharpKL
