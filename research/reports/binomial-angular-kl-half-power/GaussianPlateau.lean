import Mathlib

open MeasureTheory Set Real

private theorem translated_gaussian_integral (a c : ℝ) :
    (∫ t in Ioi c, exp (-a * (t-c)^2)) = √(π/a)/2 := by
  have he : MeasurableEmbedding (fun t : ℝ => t + -c) :=
    (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hp : (fun t : ℝ => t + -c) ⁻¹' Ioi (0:ℝ) = Ioi c := by
    ext t
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have h := he.setIntegral_map (μ := volume) (fun t => exp (-a * t^2)) (Ioi (0:ℝ))
  rw [map_add_right_eq_self, hp, integral_gaussian_Ioi] at h
  simpa [sub_eq_add_neg] using h.symm

/-- A Gaussian shifted along a plateau, integrated above any lower endpoint of the plateau. -/
theorem integral_gaussian_plateau_Ioi (a b c : ℝ) (ha : 0 < a) (hbc : b ≤ c) :
    (∫ t in Ioi b, exp (-a * (max (t-c) 0)^2)) = c-b+√(π/a)/2 := by
  let f := fun t : ℝ => exp (-a * (max (t-c) 0)^2)
  have heq0 : EqOn f (fun _ => (1:ℝ)) (Ioc b c) := by
    intro t ht
    simp [f, max_eq_right (sub_nonpos.mpr ht.2)]
  have heq1 : EqOn f (fun t => exp (-a * (t-c)^2)) (Ioi c) := by
    intro t ht
    simp [f, max_eq_left (sub_nonneg.mpr (le_of_lt (mem_Ioi.mp ht)))]
  have h0 : IntegrableOn f (Ioc b c) := by
    rw [integrableOn_congr_fun heq0 measurableSet_Ioc]
    exact integrableOn_const (measure_Ioc_lt_top.ne)
  have h1 : IntegrableOn f (Ioi c) := by
    rw [integrableOn_congr_fun heq1 measurableSet_Ioi]
    have hp : MeasurePreserving (fun t : ℝ => t + -c) volume volume :=
      measurePreserving_add_right volume (-c)
    apply Integrable.integrableOn
    simpa [Function.comp_def, sub_eq_add_neg] using
      hp.integrable_comp_of_integrable (integrable_exp_neg_mul_sq ha)
  change (∫ t in Ioi b, f t) = _
  rw [← Ioc_union_Ioi_eq_Ioi hbc, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h0 h1,
    setIntegral_congr_fun measurableSet_Ioc heq0, setIntegral_congr_fun measurableSet_Ioi heq1,
    translated_gaussian_integral]
  simp [Measure.real, volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hbc)]

theorem integral_gaussian_plateau_one_sided (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    (∫ t in Ici (-c), exp (-a * (max (t-c) 0)^2)) = 2*c+√(π/a)/2 := by
  rw [integral_Ici_eq_integral_Ioi, integral_gaussian_plateau_Ioi a (-c) c ha (by linarith)]
  ring

theorem integral_gaussian_plateau_two_sided (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    (∫ t : ℝ, exp (-a * (max (|t|-c) 0)^2)) = 2*c+√(π/a) := by
  change (∫ t : ℝ, (fun x : ℝ => exp (-a * (max (x-c) 0)^2)) |t|) = _
  rw [integral_comp_abs (f := fun x : ℝ => exp (-a * (max (x-c) 0)^2)), integral_gaussian_plateau_Ioi a 0 c ha hc]
  ring

#print axioms integral_gaussian_plateau_one_sided
#print axioms integral_gaussian_plateau_two_sided
