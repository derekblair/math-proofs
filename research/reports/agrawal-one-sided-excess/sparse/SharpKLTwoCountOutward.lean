import SharpKLOutwardBase
import Mathlib.Algebra.Order.Ring.Pow

namespace SharpKL
open Real
open scoped BigOperators

theorem fitted_one_failure {n : ℕ} (hn : 2≤n) :
    fittedMass n (n-1)=(((n-1:ℕ):ℝ)/(n:ℝ))^(n-1) := by
  rw [fitted_mass_reflect (by omega : 1≤n)]
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  unfold fittedMass
  rw [Nat.choose_one_right,Nat.cast_one,pow_one]
  have h : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp [hnR.ne']
  rw [h,one_mul]

theorem fitted_one_failure_le_half {n : ℕ} (hn : 2≤n) :
    fittedMass n (n-1)≤(1/2:ℝ) := by
  rw [fitted_one_failure hn]
  let m := n-1
  have hm : 0<m := by dsimp [m]; omega
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have he : (n:ℝ)=(m:ℝ)+1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    ring
  have hx : 0≤(1:ℝ)/(m:ℝ) := by positivity
  have hB := one_add_mul_le_pow
    (a:=(1:ℝ)/(m:ℝ)) (by linarith only [hx] : -2≤(1:ℝ)/(m:ℝ)) m
  have hInv : (1:ℝ)+1/(m:ℝ)=(n:ℝ)/(m:ℝ) := by rw [he]; field_simp [hmR.ne']
  have hM : (m:ℝ)*(1/(m:ℝ))=1 := by field_simp [hmR.ne']
  rw [hInv,hM] at hB
  have hP : 0<((n:ℝ)/(m:ℝ))^m := by positivity
  change ((m:ℝ)/(n:ℝ))^m ≤ (1:ℝ)/2
  rw [←inv_div (n:ℝ) (m:ℝ),inv_pow]
  simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) (by linarith only [hB] : 2≤((n:ℝ)/(m:ℝ))^m)

theorem two_count_outward_expansion {n : ℕ} (hn : 2≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (hq : (n:ℝ)*(1-p)≤2) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) =
      2*sqrt a*(gatedKernel n n p a +
        fittedMass n (n-1)*gatedKernel n (n-1) p a) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv,
    original_to_fitted (by omega : 0<n) hp hp',Finset.sum_range_succ]
  have hn' : n-1+1=n := by omega
  have hRem : (∑ k ∈ Finset.range n, fittedMass n k*gatedKernel n k p a) =
      fittedMass n (n-1)*gatedKernel n (n-1) p a := by
    conv_lhs => rw [←hn',Finset.sum_range_succ]
    simp only [hn']
    have hZ : (∑ k ∈ Finset.range (n-1), fittedMass n k*gatedKernel n k p a)=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hK : k+2≤n := by have := Finset.mem_range.mp hk; omega
      have hKR : (k:ℝ)+2≤n := by exact_mod_cast hK
      have hGate : (k:ℝ)≤(n:ℝ)*p := by linarith only [hq,hKR]
      simp [gatedKernel,not_lt.mpr hGate]
    rw [hZ,zero_add]
  have hFit : fittedMass n n=1 := by simp [fittedMass,hnR.ne']
  rw [hRem,hFit,one_mul,add_comm]

theorem two_count_outward_low_tilt {n : ℕ} (hn : 2≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (hq : (n:ℝ)*(1-p)≤2) (ha : a≤4/9) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  rw [two_count_outward_expansion hn hp hp' hq]
  have hKer (k : ℕ) : gatedKernel n k p a≤exp (-1) := by
    unfold gatedKernel
    split
    · exact kernel_peak _
    · positivity
  have hF0 : 0≤fittedMass n (n-1) := by unfold fittedMass; positivity
  have hM : fittedMass n (n-1)*gatedKernel n (n-1) p a≤ (1/2:ℝ)*exp (-1) :=
    (mul_le_mul_of_nonneg_left (hKer _) hF0).trans
      (mul_le_mul_of_nonneg_right (fitted_one_failure_le_half hn) (exp_pos _).le)
  have hR : sqrt a≤2/3 := by
    have he : sqrt (4/9:ℝ)=2/3 := by
      rw [show (4/9:ℝ)=(2/3)^2 by norm_num,Real.sqrt_sq_eq_abs]
      norm_num
    simpa only [he] using sqrt_le_sqrt ha
  calc
    _ ≤ 2*sqrt a*((3/2:ℝ)*exp (-1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hKer n,hM]) (by positivity)
    _ ≤ 2*(2/3:ℝ)*((3/2:ℝ)*exp (-1)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
    _ = 2/exp 1 := by rw [exp_neg,div_eq_mul_inv]; ring

theorem endpoint_score {n : ℕ} (hn : 0<n) (p : ℝ) :
    binScore n n p=-(n:ℝ)*log p := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  simp [binScore,scoreFun,hnR.ne',neg_mul]

theorem one_failure_score {n : ℕ} (hn : 2≤n) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    binScore n (n-1) p =
      ((n-1:ℕ):ℝ)*log (((n-1:ℕ):ℝ)/((n:ℝ)*p)) - log ((n:ℝ)*(1-p)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hmR : (0:ℝ)<(n-1:ℕ) := by exact_mod_cast (show 0<n-1 by omega)
  have h1 : 0<1-p := sub_pos.mpr hp'
  unfold binScore scoreFun
  rw [show n-(n-1)=1 by omega,Nat.cast_one,one_mul,one_mul,
    Real.log_div hmR.ne' (by positivity : (n:ℝ)*p ≠ 0),
    Real.log_div hmR.ne' hnR.ne', Real.log_div one_ne_zero hnR.ne',
    Real.log_mul hnR.ne' hp.ne',Real.log_mul hnR.ne' h1.ne',Real.log_one]
  ring

theorem two_count_outward_ungated {n : ℕ} (hn : 2≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (hq : (n:ℝ)*(1-p)≤2) (hq1 : 1≤(n:ℝ)*(1-p)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) =
      2*sqrt a*(kernel (a*binScore n n p) +
        fittedMass n (n-1)*kernel (a*binScore n (n-1) p)) := by
  rw [two_count_outward_expansion hn hp hp' hq]
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hN : (n:ℝ)*p<(n:ℝ) := by simpa only [mul_one] using mul_lt_mul_of_pos_left hp' hnR
  have hcast : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  unfold gatedKernel
  rw [ite_eq_left hN]
  rcases hq1.eq_or_lt with he|he
  · have hZ : (n:ℝ)*p=((n-1:ℕ):ℝ) := by rw [hcast]; linarith only [he]
    rw [ite_eq_right (not_lt.mpr hZ.ge),one_failure_score hn hp hp',←hZ,←he]
    simp [kernel]
  · have hlt : (n:ℝ)*p<((n-1:ℕ):ℝ) := by rw [hcast]; linarith only [he]
    rw [ite_eq_left hlt]

#print axioms fitted_one_failure_le_half
#print axioms two_count_outward_expansion
#print axioms two_count_outward_low_tilt
#print axioms two_count_outward_ungated
end SharpKL
