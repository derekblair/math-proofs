import SharpKLInwardMovingShape

namespace SharpKL
open Real Set

noncomputable def inwardLowerWeightSq (p u : ℝ) : ℝ :=
  ((1-p)*u^2/(2*p+(1-p)*u^2))/(1-u^2/2)

noncomputable def inwardUpperWeightSq (p u : ℝ) : ℝ :=
  (1-p)/(1-(1-p)*u^2/2)

noncomputable def inwardLowerWeight (p u : ℝ) : ℝ :=
  sqrt (inwardLowerWeightSq p u)

noncomputable def inwardUpperWeight (p u : ℝ) : ℝ :=
  sqrt (inwardUpperWeightSq p u)

private theorem unit_sq {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : u^2≤1 := by
  exact (pow_le_pow_left₀ hu.1 hu.2 2).trans_eq (one_pow _)

private theorem sq_compare {u v : ℝ} (hu : 0≤u) (huv : u≤v) : u^2≤v^2 :=
  pow_le_pow_left₀ hu huv 2

theorem inwardLowerWeight_mono_u {p : ℝ} (hp : 0<p) (hp' : p≤1) :
    MonotoneOn (inwardLowerWeight p) (Icc 0 1) := by
  intro u hu v hv huv
  apply sqrt_le_sqrt
  unfold inwardLowerWeightSq
  have hp0 : 0≤1-p := sub_nonneg.mpr hp'
  have hu0 : 0≤(1-p)*u^2 := mul_nonneg hp0 (sq_nonneg _)
  have hv0 : 0≤(1-p)*v^2 := mul_nonneg hp0 (sq_nonneg _)
  have hsu := unit_sq hu
  have hsv := unit_sq hv
  have hs := sq_compare hu.1 huv
  have hmul := mul_le_mul_of_nonneg_left hs hp0
  have hf : (1-p)*u^2/(2*p+(1-p)*u^2) ≤ (1-p)*v^2/(2*p+(1-p)*v^2) := by
    apply (div_le_div_iff₀ (by linarith only [hp,hu0]) (by linarith only [hp,hv0])).2
    nlinarith only [mul_le_mul_of_nonneg_left hmul (show 0≤2*p by positivity)]
  calc
    _ ≤ ((1-p)*v^2/(2*p+(1-p)*v^2))/(1-u^2/2) :=
      div_le_div_of_nonneg_right hf (by linarith only [hsu])
    _ ≤ _ := div_le_div_of_nonneg_left (div_nonneg hv0 (by linarith only [hp,hv0]))
      (by linarith only [hsv]) (by linarith only [hs])

theorem inwardUpperWeight_mono_u {p : ℝ} (hp : 0≤p) (hp' : p≤1) :
    MonotoneOn (inwardUpperWeight p) (Icc 0 1) := by
  intro u hu v hv huv
  apply sqrt_le_sqrt
  unfold inwardUpperWeightSq
  have hp0 : 0≤1-p := sub_nonneg.mpr hp'
  have hs := mul_le_mul_of_nonneg_left (sq_compare hu.1 huv) hp0
  have hv1 := mul_le_mul_of_nonneg_left (unit_sq hv) hp0
  exact div_le_div_of_nonneg_left hp0 (by linarith only [hp,hv1]) (by linarith only [hs])

theorem inwardLowerWeight_anti_p {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    AntitoneOn (fun p => inwardLowerWeight p u) (Ioc 0 1) := by
  intro p hp q hq hpq
  apply sqrt_le_sqrt
  unfold inwardLowerWeightSq
  have hp0 := mul_nonneg (sub_nonneg.mpr hp.2) (sq_nonneg u)
  have hq0 := mul_nonneg (sub_nonneg.mpr hq.2) (sq_nonneg u)
  apply div_le_div_of_nonneg_right _ (by linarith only [unit_sq hu])
  apply (div_le_div_iff₀ (by linarith only [hq.1,hq0]) (by linarith only [hp.1,hp0])).2
  nlinarith only [mul_le_mul_of_nonneg_right hpq (sq_nonneg u)]

theorem inwardUpperWeight_anti_p {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    AntitoneOn (fun p => inwardUpperWeight p u) (Icc 0 1) := by
  intro p hp q hq hpq
  apply sqrt_le_sqrt
  unfold inwardUpperWeightSq
  have hp1 := mul_le_mul_of_nonneg_left (unit_sq hu) (sub_nonneg.mpr hp.2)
  have hq1 := mul_le_mul_of_nonneg_left (unit_sq hu) (sub_nonneg.mpr hq.2)
  apply (div_le_div_iff₀ (by linarith only [hq.1,hq1]) (by linarith only [hp.1,hp1])).2
  nlinarith only [hpq]

#print axioms inwardLowerWeight_mono_u
#print axioms inwardUpperWeight_mono_u
#print axioms inwardLowerWeight_anti_p
#print axioms inwardUpperWeight_anti_p
end SharpKL
