import SharpKLOutwardCompact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace SharpKL
open Real Set MeasureTheory

noncomputable def clipDen (p t : ℝ) : ℝ := 1-p+p*exp (-t)

noncomputable def clipProb (p t : ℝ) : ℝ := p*exp (-t)/clipDen p t

noncomputable def clipVar (p t : ℝ) : ℝ := clipProb p t*(1-clipProb p t)

noncomputable def clipKL (p t : ℝ) : ℝ := unitKL p (clipProb p t)

private theorem clipDen_pos {p : ℝ} (hp : 0<p) (hp' : p<1) (t : ℝ) :
    0<clipDen p t := by
  unfold clipDen
  exact add_pos (sub_pos.mpr hp') (mul_pos hp (exp_pos _))

theorem clipProb_pos {p : ℝ} (hp : 0<p) (hp' : p<1) (t : ℝ) : 0<clipProb p t :=
    div_pos (mul_pos hp (exp_pos _)) (clipDen_pos hp hp' t)

theorem clip_complement {p : ℝ} (hp : 0<p) (hp' : p<1) (t : ℝ) :
    1-clipProb p t=(1-p)/clipDen p t := by
  unfold clipProb
  field_simp [(clipDen_pos hp hp' t).ne']
  unfold clipDen
  ring

theorem clipProb_lt_one {p : ℝ} (hp : 0<p) (hp' : p<1) (t : ℝ) : clipProb p t<1 := by
  apply sub_pos.mp
  rw [clip_complement hp hp']
  exact div_pos (sub_pos.mpr hp') (clipDen_pos hp hp' t)

theorem clipVar_pos {p : ℝ} (hp : 0<p) (hp' : p<1) (t : ℝ) : 0<clipVar p t :=
    mul_pos (clipProb_pos hp hp' t) (sub_pos.mpr (clipProb_lt_one hp hp' t))

theorem clipVar_eq {p : ℝ} (hp : 0<p) (hp' : p<1) (t : ℝ) :
    clipVar p t=p*(1-p)*exp (-t)/(clipDen p t)^2 := by
  unfold clipVar
  rw [clip_complement hp hp']
  unfold clipProb
  ring

theorem clipProb_zero (p : ℝ) : clipProb p 0=p := by
  unfold clipProb clipDen
  simp only [neg_zero,exp_zero,mul_one,sub_add_cancel,div_one]

theorem clipKL_zero (p : ℝ) : clipKL p 0=0 := by
  unfold clipKL
  rw [clipProb_zero,unitKL_at_mean]

theorem clipProb_anti {p : ℝ} (hp : 0<p) (hp' : p<1) : Antitone (clipProb p) := by
  intro s t hst
  unfold clipProb
  apply (div_le_div_iff₀ (clipDen_pos hp hp' t) (clipDen_pos hp hp' s)).2
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hst)) hp.le
  have hh := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hp'.le)
  unfold clipDen
  linarith only [hh]

theorem clipProb_le_mean {p t : ℝ} (hp : 0<p) (hp' : p<1) (ht : 0≤t) :
    clipProb p t≤p := by
  have h := clipProb_anti hp hp' ht
  rwa [clipProb_zero] at h

theorem clipVar_exp_compare {p s t : ℝ} (hp : 0<p) (hp' : p<1) (hst : s≤t) :
    clipVar p s≤exp (t-s)*clipVar p t := by
  have hs := clipDen_pos hp hp' s
  have ht := clipDen_pos hp hp' t
  have hd : clipDen p t≤clipDen p s := by
    unfold clipDen
    have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hst)) hp.le
    linarith only [he]
  have hR := pow_le_pow_left₀ ht.le hd 2
  rw [clipVar_eq hp hp' s,clipVar_eq hp hp' t]
  calc
    _ ≤ p*(1-p)*exp (-s)/(clipDen p t)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hR
    _ = _ := by
      rw [show -s=(t-s)+(-t) by ring,exp_add]
      ring

theorem clipVar_exp_lower {p t : ℝ} (hp : 0<p) (hp' : p≤1/2) (ht : 0≤t) :
    (p/2)*exp (-t)≤clipVar p t := by
  have hp1 : p<1 := by linarith only [hp']
  have hD : clipDen p t≤1 := by
    unfold clipDen
    have hh := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr ht)) hp.le
    linarith only [hh]
  have hden : 0<(clipDen p t)^2 := pow_pos (clipDen_pos hp hp1 t) _
  have hD2 : (clipDen p t)^2≤1 := by simpa using pow_le_pow_left₀ (clipDen_pos hp hp1 t).le hD 2
  rw [clipVar_eq hp hp1 t]
  calc
    _ ≤ p*(1-p)*exp (-t) := by
      have hL : (1:ℝ)/2≤1-p := by linarith only [hp']
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hp.le) (exp_pos (-t)).le
      linarith only [h]
    _ ≤ _ := by
      have h := div_le_div_of_nonneg_left (show 0≤p*(1-p)*exp (-t) by positivity) hden hD2
      simpa only [div_one] using h

theorem clipProb_hasDerivAt {p : ℝ} (hp : 0<p) (hp' : p<1) (t : ℝ) :
    HasDerivAt (clipProb p) (-clipVar p t) t := by
  have hE := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have hA := hE.const_mul p
  have hD := hA.const_add (1-p)
  have h := hA.div hD (clipDen_pos hp hp' t).ne'
  convert h using 1
  · rfl
  · rw [clipVar_eq hp hp']
    change -(p*(1-p)*exp (-t)/(clipDen p t)^2) =
      ((p*(exp (-t)*(-1)))*clipDen p t-(p*exp (-t))*(p*(exp (-t)*(-1))))/(clipDen p t)^2
    unfold clipDen
    ring

theorem clipKL_hasDerivAt {p : ℝ} (hp : 0<p) (hp' : p<1) (t : ℝ) :
    HasDerivAt (clipKL p) (t*clipVar p t) t := by
  have hR := clipProb_pos hp hp' t
  have hR' := clipProb_lt_one hp hp' t
  have hv0 : 0<1-clipProb p t := sub_pos.mpr hR'
  have hQ : clipProb p t/(1-clipProb p t)=p*exp (-t)/(1-p) := by
    rw [clip_complement hp hp']
    unfold clipProb
    field_simp [(clipDen_pos hp hp' t).ne',(sub_pos.mpr hp').ne']
  have hLog : log (clipProb p t)-log (1-clipProb p t)-log p+log (1-p) = -t := by
    rw [←Real.log_div hR.ne' hv0.ne',hQ,
      Real.log_div (by positivity : p*exp (-t)≠0) (sub_pos.mpr hp').ne',
      Real.log_mul hp.ne' (exp_pos _).ne',Real.log_exp]
    ring
  have h : HasDerivAt (unitKL p ∘ clipProb p)
      ((log (clipProb p t)-log (1-clipProb p t)-log p+log (1-p))*(-clipVar p t)) t :=
    (unitKL_hasDerivAt p hR hR').comp t (clipProb_hasDerivAt hp hp' t)
  rw [hLog,neg_mul_neg] at h
  exact h

theorem clipKL_integral {p : ℝ} (hp : 0<p) (hp' : p<1) (t : ℝ) :
    clipKL p t=∫ u in (0:ℝ)..t, u*clipVar p u := by
  have hd (x : ℝ) := clipKL_hasDerivAt hp hp' x
  have hrC : Continuous (clipProb p) := continuous_iff_continuousAt.mpr
    (fun x => (clipProb_hasDerivAt hp hp' x).continuousAt)
  have hC : Continuous (fun u : ℝ => u*clipVar p u) := by
    unfold clipVar
    exact continuous_id.mul (hrC.mul (continuous_const.sub hrC))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hC.intervalIntegrable _ _),
    clipKL_zero,sub_zero]

#print axioms clipVar_exp_compare
#print axioms clipVar_exp_lower
#print axioms clipKL_integral
end SharpKL
