import BernoulliUnimodal
import ArcMesh

namespace BinomialAngularKL
open Real Set Filter
open scoped Topology

private theorem sinc_antitone : AntitoneOn (fun x : ℝ => sin x / x) (Ioo 0 π) := by
  have hconv : Convex ℝ (Ioo (0:ℝ) π) := convex_Ioo _ _
  have hm : MonotoneOn (fun x : ℝ => sin x-x*cos x) (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop)
    · rw [interior_Icc]
      exact (by fun_prop : Differentiable ℝ (fun x : ℝ => sin x-x*cos x)).differentiableOn
    · rw [interior_Icc]
      intro x hx
      have hd : HasDerivAt (fun t : ℝ => sin t-t*cos t) (x*sin x) x := by
        convert (hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x)) using 1
        · rfl
        · simp only [id_eq]
          ring
      rw [hd.deriv]
      exact mul_nonneg hx.1.le (sin_pos_of_pos_of_lt_pi hx.1 hx.2).le
  refine antitoneOn_of_deriv_nonpos hconv ?_ ?_ ?_
  · exact continuous_sin.continuousOn.div continuous_id.continuousOn (fun x hx => (mem_Ioo.mp hx).1.ne')
  · rw [isOpen_Ioo.interior_eq]
    exact differentiable_sin.differentiableOn.div differentiable_id.differentiableOn
      (fun x hx => (mem_Ioo.mp hx).1.ne')
  · rw [isOpen_Ioo.interior_eq]
    intro x hx
    have h := hm (show 0 ∈ Icc (0:ℝ) π from ⟨le_rfl, pi_pos.le⟩)
      ⟨hx.1.le,hx.2.le⟩ hx.1.le
    simp at h
    have hd : HasDerivAt (fun x : ℝ => sin x / x) ((cos x * x - sin x * 1) / x ^ 2) x :=
      (hasDerivAt_sin x).div (hasDerivAt_id x) hx.1.ne'
    rw [hd.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    simp
    nlinarith

private theorem sin_sq_hasDeriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => sin x ^ 2) (sin (2*t)) t := by
  convert (hasDerivAt_sin t).pow 2 using 1
  rw [sin_two_mul]
  simp

private theorem angular_sin_difference {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π/2) :
    sin b ^ 2 - sin a ^ 2 ≥ (sin (2*b)/(2*b))*(b^2-a^2) := by
  let C := sin (2*b)/(2*b)
  let f := fun t : ℝ => sin t ^ 2 - C*t^2
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by dsimp [f]; fun_prop)
    · rw [interior_Icc]
      exact (by dsimp [f]; fun_prop : Differentiable ℝ f).differentiableOn
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := ha.trans ht.1
      have hd := (sin_sq_hasDeriv t).sub (((hasDerivAt_id t).pow 2).const_mul C)
      change HasDerivAt f _ t at hd
      rw [hd.deriv]
      have hs := sinc_antitone (show 2*t ∈ Ioo (0:ℝ) π from ⟨by positivity,by linarith [ht.2]⟩)
        (show 2*b ∈ Ioo (0:ℝ) π from ⟨by linarith,by linarith⟩) (by linarith [ht.2])
      change C ≤ sin (2*t)/(2*t) at hs
      have H := (le_div_iff₀ (show 0 < 2*t by positivity)).mp hs
      simp
      nlinarith
  have h := hm (show a ∈ Icc a b from ⟨le_rfl,hab⟩) (show b ∈ Icc a b from ⟨hab,le_rfl⟩) hab
  dsimp [f,C] at h
  nlinarith

private theorem sin_sq_interior {t : ℝ} (ht : 0 < t) (ht1 : t < π/2) :
    0 < sin t ^ 2 ∧ sin t ^ 2 < 1 := by
  have hsin := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hcos := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],ht1⟩)
  exact ⟨by positivity, by nlinarith [sin_sq_add_cos_sq t, sq_pos_of_pos hcos]⟩

private theorem bernKL_param_deriv (q : ℝ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun x => bernKL q x) ((p-q)/(p*(1-p))) p := by
  have hP : 0 < 1-p := sub_pos.mpr hp1
  have h1 := (hasDerivAt_const p (q*log q)).sub ((hasDerivAt_log hp.ne').const_mul q)
  have h2 := (hasDerivAt_const p ((1-q)*log (1-q))).sub
    (((hasDerivAt_log hP.ne').comp p ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p))).const_mul (1-q))
  have h := h1.add h2
  have he : 0-q*p⁻¹+(0-((1-q)*((1-p)⁻¹*(0-1)))) = (p-q)/(p*(1-p)) := by
    field_simp [hp.ne',hP.ne']
    ring
  have h' : HasDerivAt (fun x => (q*log q-q*log x)+((1-q)*log (1-q)-(1-q)*log (1-x)))
      ((p-q)/(p*(1-p))) p := by
    rw [← he]
    exact h
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hp hp1] with x hx
  exact bernKL_split x q hx.1.ne' (sub_pos.mpr hx.2).ne'

private theorem angular_param_deriv (q : ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t < π/2) :
    HasDerivAt (fun x => bernKL q (sin x ^ 2)) (4*(sin t ^ 2-q)/sin (2*t)) t := by
  obtain ⟨hp,hp1⟩ := sin_sq_interior ht ht1
  have h := (bernKL_param_deriv q hp hp1).comp t (sin_sq_hasDeriv t)
  have hs : sin (2*t) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have he : ((sin t ^ 2-q)/(sin t ^ 2*(1-sin t ^ 2)))*sin (2*t) =
      4*(sin t ^ 2-q)/sin (2*t) := by
    have hx : 1-sin t ^ 2=cos t ^ 2 := by linarith [sin_sq_add_cos_sq t]
    rw [hx, sin_two_mul]
    have hn : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])).ne'
    have hc : cos t ≠ 0 := (cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],ht1⟩)).ne'
    field_simp [hn,hc]
    ring
  rw [← he]
  exact h

/-- Poisson KL at squared angles for the lower branch. -/
noncomputable def poissonAngle (a b : ℝ) : ℝ := a^2*log (a^2/b^2)-a^2+b^2

private theorem poissonAngle_deriv (a : ℝ) {b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (poissonAngle a) (2*(b^2-a^2)/b) b := by
  have hd : HasDerivAt (fun x => a^2*(log (a^2)-2*log x)-a^2+x^2)
      (a^2*(0-2*b⁻¹)-0+2*b) b := by
    convert ((((hasDerivAt_const b (log (a^2))).sub ((hasDerivAt_log hb.ne').const_mul 2)).const_mul (a^2)).sub
      (hasDerivAt_const b (a^2))).add ((hasDerivAt_id b).pow 2) using 1
    · funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    · norm_num
  have he : a^2*(0-2*b⁻¹)-0+2*b=2*(b^2-a^2)/b := by
    field_simp [hb.ne']
    ring
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hb] with x hx
  have hx' : 0 < x := hx
  unfold poissonAngle
  rw [log_div (pow_ne_zero _ ha.ne') (pow_ne_zero _ hx'.ne'), log_pow, log_pow]
  push_cast
  ring

theorem bernKL_sin_ge_poissonAngle {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π/2) :
    poissonAngle a b ≤ bernKL (sin a ^ 2) (sin b ^ 2) := by
  let f := fun t : ℝ => bernKL (sin a ^ 2) (sin t ^ 2) - poissonAngle a t
  have hder (t : ℝ) (ht : 0 < t) (ht1 : t < π/2) : HasDerivAt f
      (4*(sin t ^ 2-sin a ^ 2)/sin (2*t) - 2*(t^2-a^2)/t) t :=
    (angular_param_deriv (sin a ^ 2) ht ht1).sub (poissonAngle_deriv a ha ht)
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hder t (ha.trans_le ht.1) (ht.2.trans_lt hb)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      exact (hder t (ha.trans ht.1) (ht.2.trans hb)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := ha.trans ht.1
      have ht1 : t < π/2 := ht.2.trans hb
      rw [(hder t ht0 ht1).deriv]
      apply sub_nonneg.mpr
      have hx := angular_sin_difference ha ht.1.le ht1
      have hp : 0 < sin (2*t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      apply (le_div_iff₀ hp).2
      have hEq : (2*(t^2-a^2)/t)*sin (2*t) = 4*((sin (2*t)/(2*t))*(t^2-a^2)) := by
        field_simp [ht0.ne']
        ring
      rw [hEq]
      nlinarith
  have hf : f a = 0 := by
    obtain ⟨h₁,h₂⟩ := sin_sq_interior ha (hab.trans_lt hb)
    dsimp [f,poissonAngle]
    rw [bernKL_self h₁ h₂, div_self (pow_ne_zero _ ha.ne'),log_one]
    ring
  have h := hm (show a ∈ Icc a b from ⟨le_rfl,hab⟩) (show b ∈ Icc a b from ⟨hab,le_rfl⟩) hab
  rw [hf] at h
  exact sub_nonneg.mp h

theorem bernKL_ge_poissonAngle {p q : ℝ} (hq : 0 < q) (hqP : q ≤ p) (hp : p < 1) :
    poissonAngle (angle q) (angle p) ≤ bernKL q p := by
  have hq1 : q < 1 := hqP.trans_lt hp
  have hp0 : 0 < p := hq.trans_le hqP
  have hqS : √q < 1 := (sqrt_lt' (by norm_num)).2 (by simpa using hq1)
  have hpS : √p < 1 := (sqrt_lt' (by norm_num)).2 (by simpa using hp)
  have H := bernKL_sin_ge_poissonAngle
    (show 0 < angle q from arcsin_pos.2 (sqrt_pos.2 hq))
    (show angle q ≤ angle p from arcsin_le_arcsin (sqrt_le_sqrt hqP))
    (show angle p < π/2 from arcsin_lt_pi_div_two.2 hpS)
  simpa only [angle, sin_arcsin (by linarith [sqrt_nonneg q]) hqS.le,
    sin_arcsin (by linarith [sqrt_nonneg p]) hpS.le, sq_sqrt hq.le, sq_sqrt hp0.le] using H

theorem poissonAngle_scale {s a b : ℝ} (hs : s ≠ 0) (hb : b ≠ 0) :
    poissonAngle (s*a) (s*b) = s^2*poissonAngle a b := by
  unfold poissonAngle
  have he : (s*a)^2/(s*b)^2=a^2/b^2 := by
    field_simp [hs,hb]
  rw [he]
  ring

#print axioms bernKL_sin_ge_poissonAngle
end BinomialAngularKL
