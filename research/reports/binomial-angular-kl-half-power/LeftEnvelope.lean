import Envelope

namespace BinomialAngularKL
open MeasureTheory Set Real

noncomputable def leftEnvelope (a c b t : ℝ) : ℝ :=
  exp (-a*(max (b-t-c) 0)^2)

noncomputable def leftDomain (c b : ℝ) : Set ℝ := Iic (b+c)

theorem leftEnvelope_integral {a c b : ℝ} (ha : 0<a) (hc : 0≤c) :
    (∫ t in leftDomain c b, leftEnvelope a c b t) = 2*c+√(π/a)/2 := by
  let e := (Homeomorph.neg ℝ).trans (Homeomorph.addRight b)
  have he : MeasurableEmbedding e := e.isClosedEmbedding.measurableEmbedding
  have hue : ∀ t, e t = b-t := by intro t; dsimp [e]; ring
  have hp : MeasurePreserving e volume volume := by
    have H := (measurePreserving_add_right volume b).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    exact H
  have hpre : e ⁻¹' Ici (-c) = leftDomain c b := by
    ext t
    change -c≤e t ↔ t≤b+c
    rw [hue]
    constructor <;> intro h <;> linarith
  have h := he.setIntegral_map (μ:=volume) (fun t => exp (-a*(max (t-c) 0)^2)) (Ici (-c))
  rw [hp.map_eq,hpre,integral_gaussian_plateau_one_sided a c ha hc] at h
  simpa [hue,leftEnvelope] using h.symm

theorem leftEnvelope_integrable {a c b : ℝ} (ha : 0<a) (hc : 0≤c) :
    IntegrableOn (leftEnvelope a c b) (leftDomain c b) := by
  by_contra hn
  have h := leftEnvelope_integral (b:=b) ha hc
  rw [integral_undef hn] at h
  linarith [show 0<√(π/a) from sqrt_pos.2 (div_pos pi_pos ha)]

theorem lower_grid_domination {a c b t y D : ℝ} (ha : 0≤a)
    (hnear : |t-y|≤c) (hy : y≤b) (hkl : (y-b)^2≤D) :
    t ∈ leftDomain c b ∧ exp (-a*D) ≤ leftEnvelope a c b t := by
  obtain ⟨hlo,hhi⟩ := abs_le.1 hnear
  refine ⟨?_,?_⟩
  · change t≤b+c
    linarith
  · have hs : max (b-t-c) 0 ≤ b-y := max_le (by linarith) (by linarith)
    have h := pow_le_pow_left₀ (le_max_right _ _) hs 2
    have h' : (b-y)^2=(y-b)^2 := by ring
    rw [h'] at h
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (h.trans hkl) (neg_nonpos.mpr ha))

theorem leftEnvelope_constants {a n : ℝ} (ha : 0<a) (hn : 0<n) :
    √(2*n/π) * (2*(π/(2*√2*√n)) + √(π/(a*n))/2) = √π + 1/√(2*a) := by
  have h2 : 0 < √(2:ℝ) := by positivity
  have hsn : 0 < √n := sqrt_pos.2 hn
  have hsp : 0 < √π := sqrt_pos.2 pi_pos
  have hs : 0 < √a := sqrt_pos.2 ha
  have h₁ : √(2*n/π) * (2*(π/(2*√2*√n))) = √π := by
    rw [sqrt_div (by positivity : 0≤2*n), sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp [hsp.ne',hsn.ne',h2.ne']
    nlinarith [sq_sqrt pi_pos.le]
  have h₂ : √(2*n/π) * √(π/(a*n)) = √(2/a) := by
    rw [← sqrt_mul (by positivity : 0≤2*n/π)]
    congr 1
    field_simp [ha.ne',hn.ne',pi_pos.ne']
  calc
    _ = √π + (√(2*n/π) * √(π/(a*n)))/2 := by rw [mul_add,h₁]; ring
    _ = _ := by
      rw [h₂,sqrt_div (show (0:ℝ)≤2 by norm_num),
        sqrt_mul (show (0:ℝ)≤2 by norm_num)]
      field_simp [hs.ne',h2.ne']
      nlinarith [sq_sqrt (show (0:ℝ)≤2 by norm_num)]

#print axioms leftEnvelope_integral
#print axioms lower_grid_domination
#print axioms leftEnvelope_constants
end BinomialAngularKL
