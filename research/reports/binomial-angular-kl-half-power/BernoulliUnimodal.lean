import BinomialTilt

namespace BinomialAngularKL
open Real Set

theorem bernKL_split (p q : ℝ) (hp : p ≠ 0) (hp1 : 1-p ≠ 0) :
    bernKL q p = (q*log q-q*log p)+((1-q)*log (1-q)-(1-q)*log (1-p)) := by
  unfold bernKL
  by_cases hq : q=0
  · subst q
    simp
  by_cases hq1 : 1-q=0
  · have he : q=1 := by linarith
    subst q
    simp
  rw [log_div hq hp, log_div hq1 hp1]
  ring

theorem bernKL_continuous (p : ℝ) (hp : p ≠ 0) (hp1 : 1-p ≠ 0) :
    Continuous (fun q => bernKL q p) := by
  have h : (fun q => bernKL q p) =
      (fun q => (q*log q-q*log p)+((1-q)*log (1-q)-(1-q)*log (1-p))) :=
    funext fun q => bernKL_split p q hp hp1
  rw [h]
  have hc : Continuous (fun q : ℝ => 1-q) := continuous_const.sub continuous_id
  exact (continuous_mul_log.sub (continuous_id.mul continuous_const)).add
    ((continuous_mul_log.comp hc).sub (hc.mul continuous_const))

theorem bernKL_deriv {p q : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0<q) (hq1 : q<1) :
    HasDerivAt (fun y => bernKL y p) (log (q/p)-log ((1-q)/(1-p))) q := by
  have hp' : 0<1-p := sub_pos.mpr hp1
  have hq' : 0<1-q := sub_pos.mpr hq1
  have H1 := (hasDerivAt_mul_log hq.ne').sub ((hasDerivAt_id q).mul_const (log p))
  have H2 := (hasDerivAt_const q 1).sub (hasDerivAt_id q)
  have H3 := ((hasDerivAt_mul_log hq'.ne').comp q H2).sub (H2.mul_const (log (1-p)))
  have H := H1.add H3
  have hf : ((fun x : ℝ => x*log x) - (fun x : ℝ => id x*log p)) +
    (((fun x : ℝ => x*log x) ∘ (fun x : ℝ => 1-id x)) - (fun x : ℝ => (1-id x)*log (1-p))) =
      (fun y => bernKL y p) := by
    funext y
    simpa only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,id_eq] using
      (bernKL_split p y hp.ne' hp'.ne').symm
  convert H using 1
  · exact hf.symm
  · rw [log_div hq.ne' hp.ne',log_div hq'.ne' hp'.ne']
    ring

theorem bernKL_antitone {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    AntitoneOn (fun q => bernKL q p) (Icc 0 p) := by
  have hp' : 0<1-p := sub_pos.mpr hp1
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (bernKL_continuous p hp.ne' hp'.ne').continuousOn
  · rw [interior_Icc]
    exact fun q hq => (bernKL_deriv hp hp1 hq.1 (hq.2.trans hp1)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro q hq
    have hq1 := hq.2.trans hp1
    rw [(bernKL_deriv hp hp1 hq.1 hq1).deriv]
    apply sub_nonpos.mpr
    have hrat : q/p ≤ (1-q)/(1-p) := (div_le_div_iff₀ hp hp').2 (by nlinarith [hq.2.le])
    exact log_le_log (div_pos hq.1 hp) hrat

theorem bernKL_monotone {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    MonotoneOn (fun q => bernKL q p) (Icc p 1) := by
  have hp' : 0<1-p := sub_pos.mpr hp1
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (bernKL_continuous p hp.ne' hp'.ne').continuousOn
  · rw [interior_Icc]
    exact fun q hq => (bernKL_deriv hp hp1 (hp.trans hq.1) hq.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro q hq
    have hq0 := hp.trans hq.1
    rw [(bernKL_deriv hp hp1 hq0 hq.2).deriv]
    apply sub_nonneg.mpr
    have hrat : (1-q)/(1-p) ≤ q/p := (div_le_div_iff₀ hp' hp).2 (by nlinarith [hq.1.le])
    exact log_le_log (div_pos (sub_pos.mpr hq.2) hp') hrat

theorem bernKL_self {p : ℝ} (hp : 0<p) (hp1 : p<1) : bernKL p p = 0 := by
  unfold bernKL
  rw [div_self hp.ne',div_self (sub_pos.mpr hp1).ne',log_one]
  ring

theorem bernKL_nonneg {p q : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0≤q) (hq1 : q≤1) :
    0 ≤ bernKL q p := by
  rw [← bernKL_self hp hp1]
  by_cases h : q≤p
  · exact bernKL_antitone hp hp1 ⟨hq,h⟩ ⟨hp.le,le_rfl⟩ h
  · exact bernKL_monotone hp hp1 ⟨le_rfl,hp1.le⟩ ⟨le_of_not_ge h,hq1⟩ (le_of_not_ge h)

#print axioms bernKL_deriv
#print axioms bernKL_antitone
#print axioms bernKL_monotone
#print axioms bernKL_nonneg
end BinomialAngularKL
