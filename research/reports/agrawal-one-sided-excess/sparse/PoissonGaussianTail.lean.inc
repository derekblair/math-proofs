
namespace AgrawalPoissonDensity
open Real Set MeasureTheory

theorem poissonDev_hasDerivAt {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (poissonDev q) (log (x/q)) x := by
  have hfun : poissonDev q = fun y => y*(log y-log q)-y+q := by
    -- The logarithm identity also holds at zero and for negative observations.
    funext y
    by_cases hy : y=0
    · simp [poissonDev,hy]
    · rw [poissonDev,Real.log_div hy hq.ne']
  rw [hfun,Real.log_div hx.ne' hq.ne']
  have h := ((((hasDerivAt_id x).mul ((Real.hasDerivAt_log hx.ne').sub_const (log q))).sub
    (hasDerivAt_id x)).add_const q)
  convert h using 1
  · rfl
  · simp [id]
    field_simp [hx.ne']
    ring

theorem poissonDev_pos {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (hne : x ≠ q) :
    0 < poissonDev q x := by
  have hn : q/x ≠ 1 := by
    intro h
    apply hne
    have E := (div_eq_iff hx.ne').1 h
    linarith
  have h := Real.log_lt_sub_one_of_pos (div_pos hq hx) hn
  rw [Real.log_div hq.ne' hx.ne'] at h
  have H := mul_lt_mul_of_pos_left h hx
  have E : x*(q/x)=q := by field_simp
  simp only [mul_sub,mul_one,E] at H
  rw [poissonDev,Real.log_div hx.ne' hq.ne']
  linarith

theorem poissonDev_nonneg_pos {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    0 ≤ poissonDev q x := by
  by_cases h : x = q
  · subst x
    simp [poissonDev,hq.ne']
  · exact (poissonDev_pos hq hx h).le

noncomputable def rootDev (q x : ℝ) := sqrt (2*poissonDev q x)

theorem rootDev_hasDerivAt {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (hne : x ≠ q) :
    HasDerivAt (rootDev q) (log (x/q)/rootDev q x) x := by
  have hd : 0 < 2*poissonDev q x := by linarith [poissonDev_pos hq hx hne]
  have ht := (poissonDev_hasDerivAt hq hx).const_mul 2
  have h := ht.sqrt hd.ne'
  convert h using 1
  all_goals first | rfl | (try unfold rootDev; field_simp [Real.sqrt_ne_zero'.2 hd] <;> ring)

theorem rootDev_continuousOn {q : ℝ} (hq : 0 < q) :
    ContinuousOn (rootDev q) (Ioi 0) := by
  have H : ContinuousOn (poissonDev q) (Ioi 0) :=
    fun x hx => (poissonDev_hasDerivAt hq hx).continuousAt.continuousWithinAt
  exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul H)

noncomputable def gaussianExcess (a z : ℝ) :=
    (exp (-(a/2)*z^2)-exp (-(1/2)*z^2))/sqrt (2*π)

theorem gaussianExcess_continuous (a : ℝ) : Continuous (gaussianExcess a) := by
  unfold gaussianExcess
  fun_prop

theorem gaussianExcess_nonneg {a : ℝ} (ha : a ≤ 1) (z : ℝ) :
    0 ≤ gaussianExcess a z := by
  unfold gaussianExcess
  apply div_nonneg _ (Real.sqrt_nonneg _)
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg z)]))

theorem gaussianExcess_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ z in Ioi (0:ℝ), gaussianExcess a z) = (1/sqrt a-1)/2 := by
  have ha2 : 0 < a/2 := by positivity
  have h12 : (0:ℝ)<1/2 := by norm_num
  have h1 := (integrable_exp_neg_mul_sq ha2).integrableOn (s := Ioi (0:ℝ))
  have h2 := (integrable_exp_neg_mul_sq h12).integrableOn (s := Ioi (0:ℝ))
  simp only [gaussianExcess]
  rw [MeasureTheory.integral_div, MeasureTheory.integral_sub h1 h2,
    integral_gaussian_Ioi, integral_gaussian_Ioi]
  have ht : 0 < sqrt (2*π) := by positivity
  have hsa : 0 < sqrt a := Real.sqrt_pos.2 ha
  have hE : π/(a/2)=(2*π)/a := by ring
  have hF : π/(1/2:ℝ)=2*π := by ring
  rw [hE,hF,Real.sqrt_div (by positivity : 0 ≤ 2*π) a]
  field_simp [ht.ne',hsa.ne']
  <;> ring

#print axioms poissonDev_hasDerivAt
#print axioms poissonDev_pos
#print axioms rootDev_hasDerivAt
#print axioms gaussianExcess_Ioi
end AgrawalPoissonDensity

namespace AgrawalPoissonDensity
open Real Set MeasureTheory Function

theorem gaussianExcess_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (gaussianExcess a) := by
  have ha' : 0 < a/2 := by positivity
  have h1 := integrable_exp_neg_mul_sq ha'
  have h2 := integrable_exp_neg_mul_sq (show (0:ℝ)<1/2 by norm_num)
  exact (h1.sub h2).div_const _

theorem gaussianExcess_interval {a b c : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hbc : b ≤ c) :
    (∫ x in b..c, gaussianExcess a x) ≤ (1/sqrt a-1)/2 := by
  rw [intervalIntegral.integral_of_le hbc, ← gaussianExcess_Ioi ha]
  exact setIntegral_mono_set (gaussianExcess_integrable ha).integrableOn
    (Filter.Eventually.of_forall (gaussianExcess_nonneg ha'))
    (show Ioc b c ⊆ Ioi 0 from fun _ hx => hb.trans_lt hx.1).eventuallySubset

theorem monotone_pullback_bound {l u C : ℝ} {f φ r d : ℝ → ℝ}
    (hlu : l ≤ u) (hr : ContinuousOn r (uIcc l u))
    (hd : ∀ x ∈ Ioo l u, HasDerivAt r (d x) x) (hs : ∀ x ∈ Ioo l u, 0 ≤ d x)
    (hf : IntervalIntegrable f volume l u)
    (hφ : IntervalIntegrable φ volume (r l) (r u))
    (hdom : ∀ x ∈ Ioo l u, f x ≤ C*((φ ∘ r) x * d x)) :
    (∫ x in l..u, f x) ≤ C*(∫ y in r l..r u, φ y) := by
  have hds : ∀ x ∈ Ioo (min l u) (max l u), HasDerivAt r (d x) x := by
    simpa only [min_eq_left hlu,max_eq_right hlu] using hd
  have hss : ∀ x ∈ Ioo (min l u) (max l u), 0 ≤ d x := by
    simpa only [min_eq_left hlu,max_eq_right hlu] using hs
  have hi := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    hr hds hss).2 hφ
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g:=φ) hr hds hss
  have H := intervalIntegral.integral_mono_on_of_le_Ioo hlu hf (hi.const_mul C) hdom
  rwa [intervalIntegral.integral_const_mul,hsub] at H

theorem antitone_pullback_bound {l u C : ℝ} {f φ r d : ℝ → ℝ}
    (hlu : l ≤ u) (hr : ContinuousOn r (uIcc l u))
    (hd : ∀ x ∈ Ioo l u, HasDerivAt r (d x) x) (hs : ∀ x ∈ Ioo l u, d x ≤ 0)
    (hf : IntervalIntegrable f volume l u)
    (hφ : IntervalIntegrable φ volume (r u) (r l))
    (hdom : ∀ x ∈ Ioo l u, f x ≤ C*((φ ∘ r) x * (-d x))) :
    (∫ x in l..u, f x) ≤ C*(∫ y in r u..r l, φ y) := by
  have hds : ∀ x ∈ Ioo (min l u) (max l u), HasDerivAt r (d x) x := by
    simpa only [min_eq_left hlu,max_eq_right hlu] using hd
  have hss : ∀ x ∈ Ioo (min l u) (max l u), d x ≤ 0 := by
    simpa only [min_eq_left hlu,max_eq_right hlu] using hs
  have hi := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    hr hds hss).2 hφ.symm
  have hip : IntervalIntegrable (fun x => (φ ∘ r) x * (-d x)) volume l u := by
    convert hi.neg using 1
    funext x
    change (φ ∘ r) x * (-d x) = -((φ ∘ r) x * d x)
    exact mul_neg _ _
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g:=φ) hr hds hss
  have hsub' : (∫ x in l..u, (φ ∘ r) x * (-d x)) = (∫ y in r u..r l, φ y) := by
    simp only [mul_neg,intervalIntegral.integral_neg,hsub]
    exact (intervalIntegral.integral_symm (f:=φ) (μ:=volume) (r l) (r u)).symm
  have H := intervalIntegral.integral_mono_on_of_le_Ioo hlu hf (hip.const_mul C) hdom
  rwa [intervalIntegral.integral_const_mul,hsub'] at H

#print axioms gaussianExcess_interval
#print axioms monotone_pullback_bound
#print axioms antitone_pullback_bound
end AgrawalPoissonDensity

namespace AgrawalPoissonDensity
open Real Set MeasureTheory Function

theorem rootDev_sq {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    (rootDev q x)^2 = 2*poissonDev q x :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (poissonDev_nonneg_pos hq hx))

theorem rootDev_self {q : ℝ} (hq : 0 < q) : rootDev q q = 0 := by
  simp [rootDev,poissonDev,hq.ne']

theorem rootDev_pos {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (hne : x ≠ q) :
    0 < rootDev q x := Real.sqrt_pos.2 (mul_pos (by norm_num) (poissonDev_pos hq hx hne))

theorem right_density_point {q x : ℝ} (hq : 0 < q) (hqx : q < x) :
    1/sqrt x ≤ log (x/q)/rootDev q x := by
  have hx : 0 < x := hq.trans hqx
  have L : 0 ≤ log (x/q) := (Real.log_pos ((one_lt_div hq).2 hqx)).le
  have H : (rootDev q x)^2 ≤ (sqrt x * log (x/q))^2 := by
    rw [rootDev_sq hq hx, mul_pow, Real.sq_sqrt hx.le]
    exact poissonRightDensitySq hq hqx.le
  have H' := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) L)).1 H
  change rootDev q x ≤ sqrt x * log (x/q) at H'
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hx) (rootDev_pos hq hx hqx.ne')).2
  rw [one_mul, mul_comm (log (x/q))]
  exact H'

theorem left_density_point {q x : ℝ} (hq : 0 < q) (hclip : q/6 ≤ x) (hxq : x < q) :
    1/sqrt x ≤ (3/2:ℝ)*(-(log (x/q)/rootDev q x)) := by
  have hx : 0 < x := (by positivity : 0 < q/6).trans_le hclip
  have L : 0 ≤ -log (x/q) := neg_nonneg.mpr
    (Real.log_nonpos (div_nonneg hx.le hq.le) ((div_le_one hq).2 hxq.le))
  have H : (rootDev q x)^2 ≤ ((3/2:ℝ)*(-log (x/q))*sqrt x)^2 := by
    rw [rootDev_sq hq hx, mul_pow, mul_pow, Real.sq_sqrt hx.le, neg_sq]
    nlinarith only [poissonLeftDensitySq hq hclip hxq]
  have H' := (sq_le_sq₀ (Real.sqrt_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) L) (Real.sqrt_nonneg _))).1 H
  change rootDev q x ≤ (3/2:ℝ)*(-log (x/q))*sqrt x at H'
  rw [← neg_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hx) (rootDev_pos hq hx hxq.ne)).2
  simpa only [one_mul] using H'

noncomputable def physicalExcess (a q x : ℝ) :=
  gaussianExcess a (rootDev q x) / sqrt x

theorem physicalExcess_continuousOn {a q : ℝ} (hq : 0 < q) :
    ContinuousOn (physicalExcess a q) (Ioi 0) := by
  unfold physicalExcess
  exact ((gaussianExcess_continuous _).comp_continuousOn (rootDev_continuousOn hq)).div
    Real.continuous_sqrt.continuousOn (fun x hx => (Real.sqrt_pos.2 hx).ne')

theorem poissonExcess_right_integral {a q b : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hq : 0 < q) (hb : q ≤ b) :
    (∫ x in q..b, physicalExcess a q x) ≤ (1/sqrt a-1)/2 := by
  have hsub : uIcc q b ⊆ Ioi 0 := by
    rw [uIcc_of_le hb]
    exact fun x hx => hq.trans_le hx.1
  have hr := (rootDev_continuousOn hq).mono hsub
  have hd : ∀ x ∈ Ioo q b, HasDerivAt (rootDev q) (log (x/q)/rootDev q x) x :=
    fun x hx => rootDev_hasDerivAt hq (hq.trans hx.1) hx.1.ne'
  have hs : ∀ x ∈ Ioo q b, 0 ≤ log (x/q)/rootDev q x := by
    intro x hx
    exact div_nonneg (Real.log_nonneg ((one_le_div hq).2 hx.1.le)) (Real.sqrt_nonneg _)
  have hf := ((physicalExcess_continuousOn (a:=a) hq).mono hsub).intervalIntegrable (μ:=volume)
  have hg := ((gaussianExcess_continuous a).intervalIntegrable (μ:=volume) (rootDev q q) (rootDev q b))
  have H := monotone_pullback_bound (C:=1) hb hr hd hs hf hg ?_
  · rw [one_mul, rootDev_self hq] at H
    exact H.trans (gaussianExcess_interval ha ha₁ le_rfl (Real.sqrt_nonneg _))
  · intro x hx
    have G := mul_le_mul_of_nonneg_left (right_density_point hq hx.1)
      (gaussianExcess_nonneg ha₁ (rootDev q x))
    simpa [physicalExcess,comp_apply,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using G

theorem poissonExcess_left_integral {a q l : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hq : 0 < q) (hl : q/6 ≤ l) (hlq : l ≤ q) :
    (∫ x in l..q, physicalExcess a q x) ≤ (3/4:ℝ)*(1/sqrt a-1) := by
  have hL : 0 < l := (by positivity : 0 < q/6).trans_le hl
  have hsub : uIcc l q ⊆ Ioi 0 := by
    rw [uIcc_of_le hlq]
    exact fun x hx => hL.trans_le hx.1
  have hr := (rootDev_continuousOn hq).mono hsub
  have hd : ∀ x ∈ Ioo l q, HasDerivAt (rootDev q) (log (x/q)/rootDev q x) x :=
    fun x hx => rootDev_hasDerivAt hq (hL.trans hx.1) hx.2.ne
  have hs : ∀ x ∈ Ioo l q, log (x/q)/rootDev q x ≤ 0 := by
    intro x hx
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos
      (div_nonneg (hL.trans hx.1).le hq.le) ((div_le_one hq).2 hx.2.le)) (Real.sqrt_nonneg _)
  have hf := ((physicalExcess_continuousOn (a:=a) hq).mono hsub).intervalIntegrable (μ:=volume)
  have hg := ((gaussianExcess_continuous a).intervalIntegrable (μ:=volume) (rootDev q q) (rootDev q l))
  have H := antitone_pullback_bound (C:=3/2) hlq hr hd hs hf hg ?_
  · rw [rootDev_self hq] at H
    have hNN : 0 ≤ rootDev q l := Real.sqrt_nonneg _
    have G := gaussianExcess_interval ha ha₁ le_rfl hNN
    have HH := mul_le_mul_of_nonneg_left G (by norm_num : 0 ≤ (3/2:ℝ))
    linarith
  · intro x hx
    have H := mul_le_mul_of_nonneg_left (left_density_point hq (hl.trans hx.1.le) hx.2)
      (gaussianExcess_nonneg (a:=a) ha₁ (rootDev q x))
    simpa [physicalExcess,comp_apply,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H

#print axioms right_density_point
#print axioms left_density_point
#print axioms poissonExcess_right_integral
#print axioms poissonExcess_left_integral
end AgrawalPoissonDensity

namespace AgrawalPoissonTail
open Real

noncomputable def mode (k : ℕ) := ((k:ℝ)/exp 1)^k/(k.factorial:ℝ)

theorem mode_one_over_sqrt (k : ℕ) (hk : 0 < k) :
    mode k ≤ 1/sqrt (2*π*(k:ℝ)) := by
  unfold mode
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul,mul_one,mul_comm] using Stirling.le_factorial_stirling k

theorem inv_sqrt_lattice_le (N : ℕ) :
    (∑ k ∈ Finset.range N, 1/sqrt ((k:ℝ)+1)) ≤ 2*sqrt (N:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hx : (0:ℝ) ≤ n := by positivity
    have hy : (0:ℝ) < (n:ℝ)+1 := by positivity
    let u := sqrt ((n:ℝ)+1)
    let v := sqrt (n:ℝ)
    have hu : 0 < u := Real.sqrt_pos.2 hy
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have huv : v ≤ u := Real.sqrt_le_sqrt (by linarith)
    have hus : u^2=(n:ℝ)+1 := Real.sq_sqrt hy.le
    have hvs : v^2=(n:ℝ) := Real.sq_sqrt hx
    have heq : (u-v)*(u+v)=1 := by nlinarith
    have hp := mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr huv)
    have H : 1/u ≤ 2*(u-v) := by
      apply (div_le_iff₀ hu).2
      nlinarith
    change (∑ k ∈ Finset.range n, 1/sqrt ((k:ℝ)+1)) + 1/u ≤ 2*u
    change (∑ k ∈ Finset.range n, 1/sqrt ((k:ℝ)+1)) ≤ 2*v at ih
    linarith

theorem tail_scalar {q a : ℝ} (hq : 900 ≤ q) (ha : 1/169 ≤ a) :
    (1+(5/6:ℝ)*sqrt q)*exp (-(8/15:ℝ)*a*q) ≤ 26*exp (-480*a) := by
  have h0 : 0 ≤ q := by linarith
  let t := (q-900)/1800
  have hs : sqrt q ≤ 30+(q-900)/60 := by
    nlinarith [sq_nonneg (sqrt q-30),Real.sq_sqrt h0]
  have hsize : 1+(5/6:ℝ)*sqrt q ≤ 26*(1+t) := by
    dsimp [t]
    linarith
  have hsize' : 1+(5/6:ℝ)*sqrt q ≤ 26*exp t :=
    hsize.trans (mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp t) (by norm_num))
  have hin : t+(-(8/15:ℝ)*a*q) ≤ -480*a := by
    dsimp [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ha)]
  calc
    _ ≤ (26*exp t)*exp (-(8/15:ℝ)*a*q) :=
      mul_le_mul_of_nonneg_right hsize' (Real.exp_pos _).le
    _ = 26*exp (t+(-(8/15:ℝ)*a*q)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hin) (by norm_num)

#print axioms mode_one_over_sqrt
#print axioms inv_sqrt_lattice_le
#print axioms tail_scalar
end AgrawalPoissonTail
