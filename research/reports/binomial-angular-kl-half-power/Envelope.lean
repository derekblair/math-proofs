import GaussianPlateau

namespace BinomialAngularKL
open MeasureTheory Real

noncomputable def gaussianEnvelope (a c b t : ℝ) : ℝ :=
  exp (-a*(max (|t-b|-c) 0)^2)

theorem gaussianEnvelope_le_of_near {a c b x y D : ℝ} (ha : 0≤a)
    (hnear : |x-y|≤c) (hkl : (y-b)^2≤D) :
    exp (-a*D) ≤ gaussianEnvelope a c b x := by
  have htri : |x-b|≤|x-y|+|y-b| := by
    rw [← show x-y+(y-b)=x-b by ring]
    exact abs_add_le _ _
  have hmax : max (|x-b|-c) 0 ≤ |y-b| :=
    max_le (by linarith) (abs_nonneg _)
  have hn : 0 ≤ max (|x-b|-c) 0 := le_max_right _ _
  have hs := (pow_le_pow_left₀ hn hmax 2)
  rw [sq_abs] at hs
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hs.trans hkl) (neg_nonpos.mpr ha))

theorem gaussianEnvelope_integrable {a c b : ℝ} (ha : 0<a) (hc : 0≤c) :
    Integrable (gaussianEnvelope a c b) := by
  let g := fun t : ℝ => exp (-a*(max (|t|-c) 0)^2)
  have hg : Integrable g := by
    by_contra h
    have he := integral_gaussian_plateau_two_sided a c ha hc
    rw [show (fun t : ℝ => exp (-a*(max (|t|-c) 0)^2)) = g by rfl, integral_undef h] at he
    have hn : 0 < √(π/a) := sqrt_pos.2 (div_pos pi_pos ha)
    linarith
  have hp : MeasurePreserving (fun t : ℝ => t + -b) volume volume :=
    measurePreserving_add_right volume (-b)
  change Integrable (fun t : ℝ => exp (-a*(max (|t-b|-c) 0)^2))
  simpa [g,Function.comp_def,sub_eq_add_neg] using hp.integrable_comp_of_integrable hg

theorem gaussianEnvelope_integral {a c b : ℝ} (ha : 0<a) (hc : 0≤c) :
    (∫ t : ℝ, gaussianEnvelope a c b t) = 2*c+√(π/a) := by
  let g := fun t : ℝ => exp (-a*(max (|t|-c) 0)^2)
  have he := integral_add_right_eq_self (μ:=volume) g (-b)
  have hh := integral_gaussian_plateau_two_sided a c ha hc
  simpa [gaussianEnvelope,g,sub_eq_add_neg] using he.trans hh

theorem gaussianEnvelope_constants {a n : ℝ} (ha : 0<a) (hn : 0<n) :
    √(2*n/π) * (2*(π/(2*√2*√n)) + √(π/(a*n))) = √π + √(2/a) := by
  have h2 : 0 < √(2:ℝ) := by positivity
  have hsn : 0 < √n := sqrt_pos.2 hn
  have hsp : 0 < √π := sqrt_pos.2 pi_pos
  have h₁ : √(2*n/π) * (2*(π/(2*√2*√n))) = √π := by
    rw [sqrt_div (by positivity : 0≤2*n), sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp [hsp.ne',hsn.ne',h2.ne']
    nlinarith [sq_sqrt pi_pos.le]
  have h₂ : √(2*n/π) * √(π/(a*n)) = √(2/a) := by
    rw [← sqrt_mul (by positivity : 0≤2*n/π)]
    congr 1
    field_simp [ha.ne',hn.ne',pi_pos.ne']
  rw [mul_add,h₁,h₂]

#print axioms gaussianEnvelope_le_of_near
#print axioms gaussianEnvelope_integrable
#print axioms gaussianEnvelope_integral
#print axioms gaussianEnvelope_constants
end BinomialAngularKL
