import BernoulliUnimodal
import OutwardCells
import ModeEnvelope

namespace BinomialAngularKL
open MeasureTheory Real Set

noncomputable def angleProb (t : ℝ) : ℝ := sin t ^ 2

theorem angleProb_angle {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    angleProb (angle q)=q := by
  unfold angleProb angle
  have hsq : √q≤1 := (sqrt_le_left (by norm_num)).2 (by simpa using hq1)
  rw [sin_arcsin (by linarith [sqrt_nonneg q]) hsq, sq_sqrt hq]

theorem angleProb_mem (t : ℝ) : angleProb t ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,sin_sq_le_one _⟩

theorem angleProb_mono : MonotoneOn angleProb (Icc (0:ℝ) (π/2)) := by
  intro x hx y hy hxy
  apply pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos]))
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1,pi_pos]) hy.2 hxy

noncomputable def sharpAngularKernel (a p : ℝ) : ℝ → ℝ :=
  (Icc (0:ℝ) (π/2)).indicator (fun t => exp (-a*bernKL (angleProb t) p))

theorem mode_mem {p : ℝ} : angle p ∈ Icc (0:ℝ) (π/2) :=
  ⟨arcsin_nonneg.2 (sqrt_nonneg _), arcsin_le_pi_div_two _⟩

theorem sharpAngularKernel_at_mode {p a : ℝ} (hp : 0<p) (hp1 : p<1) :
    sharpAngularKernel a p (angle p)=1 := by
  unfold sharpAngularKernel
  rw [indicator_of_mem mode_mem,angleProb_angle hp.le hp1.le,bernKL_self hp hp1]
  simp

theorem sharpAngularKernel_nonneg (a p t : ℝ) :
    0 ≤ sharpAngularKernel a p t := by
  unfold sharpAngularKernel
  by_cases ht : t ∈ Icc (0:ℝ) (π/2)
  · rw [indicator_of_mem ht]
    exact exp_nonneg _
  · rw [indicator_of_notMem ht]

theorem sharpAngularKernel_integrable {a p : ℝ} (hp : 0<p) (hp1 : p<1) :
    Integrable (sharpAngularKernel a p) := by
  have hf : Continuous (fun t => exp (-a*bernKL (angleProb t) p)) :=
    continuous_exp.comp (continuous_const.mul
      ((bernKL_continuous p hp.ne' (sub_pos.mpr hp1).ne').comp (by unfold angleProb; fun_prop)))
  exact hf.integrableOn_Icc.integrable_indicator measurableSet_Icc

theorem sharpAngularKernel_lhs {a p : ℝ} (ha : 0≤a) (hp : 0<p) (hp1 : p<1) :
    MonotoneOn (sharpAngularKernel a p) (Iic (angle p)) := by
  intro x hx y hy hxy
  by_cases hx' : x ∈ Icc (0:ℝ) (π/2)
  · have hy' : y ∈ Icc (0:ℝ) (π/2) := ⟨hx'.1.trans hxy,hy.trans mode_mem.2⟩
    have qxy := angleProb_mono hx' hy' hxy
    have qy : angleProb y ≤ p := by
      simpa [angleProb_angle hp.le hp1.le] using angleProb_mono hy' mode_mem hy
    have H := bernKL_antitone hp hp1
      (show angleProb x ∈ Icc 0 p from ⟨(angleProb_mem _).1,qxy.trans qy⟩)
      (show angleProb y ∈ Icc 0 p from ⟨(angleProb_mem _).1,qy⟩) qxy
    unfold sharpAngularKernel
    rw [indicator_of_mem hx',indicator_of_mem hy']
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left H (neg_nonpos.mpr ha))
  · unfold sharpAngularKernel at ⊢
    rw [indicator_of_notMem hx']
    exact sharpAngularKernel_nonneg a p y

theorem sharpAngularKernel_rhs {a p : ℝ} (ha : 0≤a) (hp : 0<p) (hp1 : p<1) :
    AntitoneOn (sharpAngularKernel a p) (Ici (angle p)) := by
  intro x hx y hy hxy
  by_cases hy' : y ∈ Icc (0:ℝ) (π/2)
  · have hx' : x ∈ Icc (0:ℝ) (π/2) := ⟨mode_mem.1.trans hx,hxy.trans hy'.2⟩
    have qxy := angleProb_mono hx' hy' hxy
    have qx : p ≤ angleProb x := by
      simpa [angleProb_angle hp.le hp1.le] using angleProb_mono mode_mem hx' hx
    have H := bernKL_monotone hp hp1
      (show angleProb x ∈ Icc p 1 from ⟨qx,(angleProb_mem _).2⟩)
      (show angleProb y ∈ Icc p 1 from ⟨qx.trans qxy,(angleProb_mem _).2⟩) qxy
    unfold sharpAngularKernel
    rw [indicator_of_mem hx',indicator_of_mem hy']
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left H (neg_nonpos.mpr ha))
  · unfold sharpAngularKernel at ⊢
    rw [indicator_of_notMem hy']
    exact sharpAngularKernel_nonneg a p x

#print axioms sharpAngularKernel_integrable
#print axioms sharpAngularKernel_lhs
#print axioms sharpAngularKernel_rhs
end BinomialAngularKL
