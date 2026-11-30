import Mathlib

namespace BinomialAngularKL

open Real Set

theorem arcsin_convex_nonnegative : ConvexOn ℝ (Icc (0:ℝ) 1) arcsin := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) continuous_arcsin.continuousOn
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_arcsin (by linarith [hx.1]) hx.2.ne).differentiableAt.differentiableWithinAt
  · rw [interior_Icc, deriv_arcsin]
    intro x hx y hy hxy
    have hxy2 : x^2 ≤ y^2 := pow_le_pow_left₀ hx.1.le hxy _
    have hy' : 0 < √(1-y^2) := sqrt_pos.2 (by nlinarith [hy.1,hy.2])
    have hs : √(1-y^2) ≤ √(1-x^2) := sqrt_le_sqrt (by linarith)
    exact one_div_le_one_div_of_le hy' hs

/-- A sharper chord bound than the chord to x=1: only sqrt(1/n)≤1/sqrt2
is needed for every nontrivial binomial grid. -/
theorem arcsin_small_chord {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ √(2:ℝ)/2) :
    arcsin t ≤ (π/(2*√(2:ℝ)))*t := by
  let c : ℝ := √(2:ℝ)/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    have h : √(2:ℝ) ≤ 2 := (sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith
  have hab : t/c ≤ 1 := (div_le_one hc).2 h₁
  have hbc : arcsin c = π/4 := by
    dsimp [c]
    rw [← sin_pi_div_four]
    exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  have h := arcsin_convex_nonnegative.2
    (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show c∈Icc 0 1 from ⟨hc.le,hc1⟩)
    (sub_nonneg.mpr hab) (div_nonneg h₀ hc.le)
    (show 1-t/c+t/c=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,arcsin_zero,hbc] at h
  rw [div_mul_cancel₀ t hc.ne'] at h
  have he : t/c*(π/4) = (π/(2*√(2:ℝ)))*t := by
    dsimp [c]
    have h2 : √(2:ℝ) ≠ 0 := by positivity
    field_simp [h2]
    ring
  exact h.trans_eq he

#print axioms arcsin_convex_nonnegative
#print axioms arcsin_small_chord
end BinomialAngularKL

namespace BinomialAngularKL
open Real Set

noncomputable def angle (q : ℝ) : ℝ := arcsin (√q)

private theorem angle_derivative {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    HasDerivAt angle (1/(2*√(q*(1-q)))) q := by
  have hsq : 0 < √q := sqrt_pos.2 h₀
  have hs1 : √q < 1 := (sqrt_lt' (by norm_num)).2 (by simpa using h₁)
  have h := (hasDerivAt_arcsin (by linarith) hs1.ne).comp q (hasDerivAt_sqrt h₀.ne')
  have he : 1 / √(1 - √q ^ 2) * (1 / (2 * √q)) = 1/(2*√(q*(1-q))) := by
    rw [sq_sqrt h₀.le, sqrt_mul h₀.le]
    ring
  rw [he] at h
  exact h

/-- On the decreasing half of the arcsine density the angular width of a
window is at most the width of the same window starting at zero. -/
theorem left_mesh_width {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (hu₁ : u+h ≤ 1/2) : angle (u+h)-angle u ≤ angle h := by
  let g := fun x => angle (x+h)-angle x
  have hm : AntitoneOn g (Icc (0:ℝ) ((1/2)-h)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (((continuous_arcsin.comp continuous_sqrt).comp (continuous_id.add continuous_const)).sub
          (continuous_arcsin.comp continuous_sqrt)).continuousOn
    · rw [interior_Icc]
      intro x hx
      have ha := angle_derivative (q:=x+h) (by linarith [hx.1]) (by linarith [hx.2])
      have hb := angle_derivative (q:=x) hx.1 (by linarith [hx.2])
      have hc := (ha.comp x ((hasDerivAt_id x).add_const h)).sub hb
      exact hc.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      have ha := angle_derivative (q:=x+h) (by linarith [hx.1]) (by linarith [hx.2])
      have hb := angle_derivative (q:=x) hx.1 (by linarith [hx.2])
      have hc := (ha.comp x ((hasDerivAt_id x).add_const h)).sub hb
      have hdc : deriv g x =
          1/(2*√((x+h)*(1-(x+h)))) - 1/(2*√(x*(1-x))) := by
        have hf : (angle ∘ fun y => id y+h) - angle = g := by
          funext y
          rfl
        rw [hf] at hc
        simpa using hc.deriv
      have hprod : x*(1-x) ≤ (x+h)*(1-(x+h)) := by
        have hp := mul_nonneg hh (show 0 ≤ 1-2*x-h by linarith [hx.2])
        nlinarith
      have hxpos : 0 < 2*√(x*(1-x)) :=
        mul_pos (by norm_num) (sqrt_pos.2 (mul_pos hx.1 (by linarith [hx.2])))
      rw [hdc]
      exact sub_nonpos.mpr (one_div_le_one_div_of_le hxpos
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hprod) (by norm_num)))
  have h := hm (show (0:ℝ)∈Icc 0 ((1/2)-h) from ⟨le_rfl,by linarith⟩)
    (show u∈Icc 0 ((1/2)-h) from ⟨hu,by linarith⟩) hu
  simpa [g,angle] using h

#print axioms left_mesh_width
end BinomialAngularKL

namespace BinomialAngularKL
open Real

theorem angle_reflection {q : ℝ} (h₀ : 0 ≤ q) (_h₁ : q ≤ 1) :
    angle (1-q) = π/2-angle q := by
  have ha : 0 ≤ angle q := arcsin_nonneg.2 (sqrt_nonneg q)
  have hb : angle q ≤ π/2 := arcsin_le_pi_div_two _
  have hc : cos (angle q) = √(1-q) := by
    rw [angle,cos_arcsin, sq_sqrt h₀]
  have hs : sin (π/2-angle q) = √(1-q) := by rw [sin_pi_div_two_sub, hc]
  unfold angle
  rw [← hs]
  exact arcsin_sin (by linarith [pi_pos]) (by linarith)

theorem right_mesh_width {u h : ℝ} (h₀ : 1/2 ≤ u) (hh : 0 ≤ h)
    (h₁ : u+h ≤ 1) : angle (u+h)-angle u ≤ angle h := by
  have hs := left_mesh_width (u:=1-(u+h)) (h:=h) (by linarith) hh (by linarith)
  rw [show 1-(u+h)+h=1-u by ring, angle_reflection (by linarith : 0≤u) (by linarith : u≤1),
     angle_reflection (by linarith : 0≤u+h) h₁] at hs
  linarith

#print axioms angle_reflection
#print axioms right_mesh_width
end BinomialAngularKL
