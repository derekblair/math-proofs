import SharpKLInwardTinyPScalar
import SharpKLInwardLattice
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace SharpKL
open Real Set MeasureTheory

theorem tiny_gaussian_window {b l u : ℝ} (hb : 0<b) (hl : 0≤l) (hu : l≤u) :
    (∫ t in l..u, exp (-b*t^2))≤sqrt (π/b)/2 := by
  rw [intervalIntegral.integral_of_le hu,←integral_gaussian_Ioi b]
  exact setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    (Filter.Eventually.of_forall fun _ h => hl.trans_lt h.1)

theorem tiny_physical_weight {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    jacWeight (1/2) (t^2)≤sqrt 2 := by
  have ht2 : t^2≤1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  have hh := jacWeight_mono (ρ:=1/2) (by norm_num) (by norm_num)
    (show t^2∈Icc (0:ℝ) 1 from ⟨sq_nonneg _,ht2⟩)
    (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) ht2
  have he : jacWeight (1/2) 1=sqrt 2 := by
    unfold jacWeight
    rw [show (1:ℝ)-1/2*1=2⁻¹ by norm_num,←sqrt_inv,inv_inv]
  exact hh.trans_eq he

theorem tiny_left_gaussian_pointwise {p σ t : ℝ} (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ))
    (hσ : 0≤σ) (ht : t∈Icc (0:ℝ) 1) (hCut : sqrt (2*sqrt p)≤t) :
    inwardLeftG p σ (t^2)*jacWeight (1/2) (t^2)≤
      (2*exp (-1)*sqrt 2)*exp (-(23*σ/4)*t^2) := by
  have ht2 : t^2≤1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  have he := pow_le_pow_left₀ (sqrt_nonneg (2*sqrt p)) hCut 2
  rw [sq_sqrt (by positivity : 0≤2*sqrt p)] at he
  have hR : t^2/2∈Icc (sqrt p) 1 := ⟨by linarith only [he],by linarith only [ht2]⟩
  have hKL := inward_tinyP_gate_linear hp hp' hR
  have hZ := mul_le_mul_of_nonneg_left hKL hσ
  have hExp : exp (-(σ*unitUpperKL p (t^2/2))/2)≤exp (-(23*σ/4)*t^2) :=
    exp_le_exp.mpr (by nlinarith only [hZ])
  have hK := (kernel_upper_exp_half (σ*unitUpperKL p (t^2/2))).trans
    (mul_le_mul_of_nonneg_left hExp (show (0:ℝ)≤2*exp (-1) by positivity))
  unfold inwardLeftG inwardLeftZ
  have hh := mul_le_mul hK (tiny_physical_weight ht) (jacWeight_nonneg _ _) (by positivity)
  exact hh.trans_eq (by ring)

theorem tiny_gaussian_normalized_constant {σ : ℝ} (hσ : 0<σ) :
    2*sqrt (σ/π)*(2*exp (-1)*sqrt 2)*(sqrt (π/(23*σ/4))/2)≤1/2 := by
  have hQ : 0<23*σ/4 := by positivity
  have hRoot : sqrt (σ/π)*sqrt (π/(23*σ/4))=2/sqrt 23 := by
    rw [←sqrt_mul (by positivity : 0≤σ/π)]
    rw [show σ/π*(π/(23*σ/4))=4/23 by
      field_simp [hσ.ne',Real.pi_pos.ne'] <;> ring]
    rw [sqrt_div (by norm_num : (0:ℝ)≤4)]
    rw [show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  have hEq : 2*sqrt (σ/π)*(2*exp (-1)*sqrt 2)*(sqrt (π/(23*σ/4))/2) =
      4*sqrt 2/(exp 1*sqrt 23) := by
    rw [exp_neg]
    calc
      _ = 2*(sqrt (σ/π)*sqrt (π/(23*σ/4)))*(exp (1:ℝ))⁻¹*sqrt 2 := by ring
      _ = _ := by rw [hRoot]; ring
  rw [hEq]
  have he : (8/3:ℝ)≤exp 1 := by linarith only [exp_one_gt_d9]
  have h23 : (9/2:ℝ)≤sqrt 23 := by
    apply nonneg_le_nonneg_of_sq_le_sq (sqrt_nonneg _)
    rw [←pow_two,←pow_two,sq_sqrt (by norm_num : (0:ℝ)≤23)]
    norm_num
  have h2 : sqrt (2:ℝ)≤3/2 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    rw [←pow_two,←pow_two,sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  apply (div_le_iff₀ (by positivity)).2
  have hh := mul_le_mul he h23 (by norm_num) (exp_pos _).le
  nlinarith only [hh,h2]

#print axioms tiny_left_gaussian_pointwise
#print axioms tiny_gaussian_normalized_constant
end SharpKL

