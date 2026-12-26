import SharpKLTwoCountBracket

namespace SharpKL
open Real Set

noncomputable def outwardPair (n : ℕ) (p : ℝ) : ℝ :=
    kernel (binScore n n p)+fittedMass n (n-1)*kernel (binScore n (n-1) p)

private theorem binScore_p_deriv (n k : ℕ) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    HasDerivAt (binScore n k) (-(k:ℝ)/p+((n-k:ℕ):ℝ)/(1-p)) p := by
  unfold binScore
  exact score_hasDerivAt _ _ _ hp hp'

private theorem fitted_neg_exp {n k : ℕ} (hn : 0<n) {p : ℝ}
    (hp : 0<p) (hp' : p<1) :
    fittedMass n k*exp (-binScore n k p)=actualMass n k p := by
  rw [←fitted_tilt hn hp hp',mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]

theorem outwardPair_deriv {n : ℕ} (hn : 2≤n) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    HasDerivAt (outwardPair n) ((n:ℝ)*p^(n-2)*
      (p*(binScore n n p-1)+((n:ℝ)*(1-p)-1)*(binScore n (n-1) p-1))) p := by
  have hn0 : 0<n := by omega
  have hp1 : 0<1-p := sub_pos.mpr hp'
  have h0 := (kernel_hasDerivAt (binScore n n p)).comp p (binScore_p_deriv n n hp hp')
  have h1 := (kernel_hasDerivAt (binScore n (n-1) p)).comp p (binScore_p_deriv n (n-1) hp hp')
  have h0Mass : actualMass n n p=p^n := by simp [actualMass]
  have h0Exp : exp (-binScore n n p)=p^n := by
    have h := fitted_neg_exp (k:=n) hn0 hp hp'
    have hfit : fittedMass n n=1 := by
      have hnR : (0:ℝ)<n := by exact_mod_cast hn0
      simp [fittedMass,hnR.ne']
    rw [hfit,one_mul,h0Mass] at h
    exact h
  have h1Mass : actualMass n (n-1) p = ((n:ℝ)*(1-p))*p^(n-1) := by
    unfold actualMass
    rw [Nat.choose_symm (by omega : 1≤n),Nat.choose_one_right,
      show n-(n-1)=1 by omega,pow_one]
    ring
  have h1Exp : fittedMass n (n-1)*exp (-binScore n (n-1) p) =
      ((n:ℝ)*(1-p))*p^(n-1) := by rw [fitted_neg_exp hn0 hp hp',h1Mass]
  have h := h0.add (h1.const_mul (fittedMass n (n-1)))
  change HasDerivAt (outwardPair n) _ p at h
  simp only [Nat.sub_self,Nat.cast_zero,zero_div,add_zero,show n-(n-1)=1 by omega,Nat.cast_one,
    h0Exp] at h
  have hR1 : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have hPow0 : p^n=p^(n-2)*p^2 := by
    rw [←pow_add, show n-2+2=n by omega]
  have hPow1 : p^(n-1)=p^(n-2)*p := by
    calc
      _ = p^(n-2+1) := by rw [show n-2+1=n-1 by omega]
      _ = _ := pow_succ _ _
  convert h using 1
  calc
    _ = (1-binScore n n p)*p^n*(-(n:ℝ)/p) +
      (fittedMass n (n-1)*exp (-binScore n (n-1) p))*
      ((1-binScore n (n-1) p)*(-((n-1:ℕ):ℝ)/p+1/(1-p))) := by
      rw [h1Exp,hR1,hPow0,hPow1]
      field_simp [hp.ne',hp1.ne']
      ring
    _ = _ := by ring

private theorem outwardPair_eq_deriv {n : ℕ} (hn : 2≤n) {p : ℝ}
    (hp : 0<p) (hp' : p<1) (hq : 1≤(n:ℝ)*(1-p)) (hq' : (n:ℝ)*(1-p)≤2) :
    2*deriv (signedMoment n p) 0 = 2*outwardPair n p := by
  have h := two_count_outward_ungated (a:=1) hn hp hp' hq' hq
  simpa only [sqrt_one,mul_one,one_mul,sub_self,outwardPair] using h

theorem two_count_at_one_sharp {n : ℕ} (hn : 10≤n) {p : ℝ}
    (hp : 0<p) (hp' : p<1)
    (hq : 1≤(n:ℝ)*(1-p)) (hq' : (n:ℝ)*(1-p)≤2) :
    2*deriv (signedMoment n p) 0 ≤ 2/exp 1 := by
  let v := 1-1/(n:ℝ)
  have hn2 : 2≤n := by omega
  have h10 : (10:ℝ)≤n := by exact_mod_cast hn
  have hnR : (0:ℝ)<n := by linarith only [h10]
  have hVq : (n:ℝ)*(1-v)=1 := by dsimp [v]; field_simp [hnR.ne']; ring
  have hV1 : v<1 := by
    dsimp [v]
    have hh : (0:ℝ)<1/(n:ℝ) := by positivity
    linarith only [hh]
  have hm : p≤v := by
    by_contra ht
    have h := mul_lt_mul_of_pos_left (show 1-p<1-v by linarith only [ht]) hnR
    linarith only [h,hq,hVq]
  have hV0 : 0<v := hp.trans_le hm
  have hD (q : ℝ) (hqMem : q ∈ Icc p v) := outwardPair_deriv hn2
    (hp.trans_le hqMem.1) (hqMem.2.trans_lt hV1)
  have hMono : MonotoneOn (outwardPair n) (Icc p v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun q h => (hD q h).continuousAt.continuousWithinAt)
    · intro q hqMem
      exact (hD q (interior_subset hqMem)).differentiableAt.differentiableWithinAt
    · intro q hqMem
      have hr : q ∈ Icc p v := interior_subset hqMem
      rw [(hD q hr).deriv]
      have hq0 : 0<q := hp.trans_le hr.1
      have hqL := mul_le_mul_of_nonneg_left (show 1-v≤1-q by linarith only [hr.2]) hnR.le
      have hqU := mul_le_mul_of_nonneg_left (show 1-q≤1-p by linarith only [hr.1]) hnR.le
      exact mul_nonneg (by positivity) (two_count_slope_bracket_score hn hq0
        (hr.2.trans_lt hV1) (by linarith only [hqL,hVq]) (hqU.trans hq'))
  have hComp := hMono (left_mem_Icc.mpr hm) (right_mem_Icc.mpr hm) hm
  have hqV1 : 1≤(n:ℝ)*(1-v) := hVq.ge
  have hqV2 : (n:ℝ)*(1-v)≤2 := by rw [hVq]; norm_num
  have h := endpoint_only_sharp (by omega : 0<n) hV0 hV1 (show (1:ℝ)≤1 from le_rfl) hVq.le
  simp only [mul_one,sqrt_one,sub_self] at h
  rw [outwardPair_eq_deriv hn2 hV0 hV1 hqV1 hqV2] at h
  rw [outwardPair_eq_deriv hn2 hp hp' hq hq']
  linarith only [hComp,h]

theorem two_count_close_strip_sharp {n : ℕ} (hn : 10≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a) (ha' : a≤1)
    (hq : (n:ℝ)*(1-p)≤11/8) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  by_cases h1 : (n:ℝ)*(1-p)≤1
  · exact endpoint_only_sharp (by omega) hp hp' ha' h1
  have h1' := le_of_not_ge h1
  exact (two_count_close_tilt_to_one hn hp hp' ha ha' h1' hq).trans
    (two_count_at_one_sharp hn hp hp' h1' (hq.trans (by norm_num)))

#print axioms outwardPair_deriv
#print axioms two_count_at_one_sharp
#print axioms two_count_close_strip_sharp
end SharpKL
