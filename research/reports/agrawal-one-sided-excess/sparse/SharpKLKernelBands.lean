import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpKL
open Set Real

noncomputable def kernel (x : ℝ) : ℝ := x * exp (-x)

private theorem hasDerivAt_expNeg (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (-t)) (- exp (-x)) x := by
  convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg using 1
  · rfl
  · ring

theorem kernel_hasDerivAt (x : ℝ) :
    HasDerivAt kernel ((1-x)*exp (-x)) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_expNeg x) using 1
  · rfl
  · simp only [id_eq]
    ring

private theorem kernel_diff : Differentiable ℝ kernel :=
  fun x => (kernel_hasDerivAt x).differentiableAt

theorem kernel_mono : MonotoneOn kernel (Iic 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic _) kernel_diff.continuous.continuousOn
    kernel_diff.differentiableOn
  intro x hx
  rw [(kernel_hasDerivAt x).deriv]
  have hm : x ∈ Iic (1:ℝ) := interior_subset hx
  exact mul_nonneg (sub_nonneg.mpr hm) (exp_pos _).le

theorem kernel_anti : AntitoneOn kernel (Ici 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) kernel_diff.continuous.continuousOn
    kernel_diff.differentiableOn
  intro x hx
  rw [(kernel_hasDerivAt x).deriv]
  have hm : x ∈ Ici (1:ℝ) := interior_subset hx
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (exp_pos _).le

theorem kernel_peak (x : ℝ) : kernel x ≤ exp (-1) := by
  have h : kernel (1:ℝ) = exp (-1) := by simp [kernel]
  rw [← h]
  rcases le_total x 1 with hx | hx
  · exact kernel_mono hx (show (1:ℝ) ∈ Iic 1 from by simp) hx
  · exact kernel_anti (show (1:ℝ) ∈ Ici 1 from by simp) hx hx

theorem kernel_left_band {x u b : ℝ} (hx : x ≤ u) (hu : u ≤ 1)
    (hb : kernel u ≤ b) : kernel x ≤ b :=
  (kernel_mono (le_trans hx hu) hu hx).trans hb

theorem kernel_right_band {x l b : ℝ} (hx : l ≤ x) (hl : 1 ≤ l)
    (hb : kernel l ≤ b) : kernel x ≤ b :=
  (kernel_anti hl (le_trans hl hx) hx).trans hb

theorem exp_neg_upper_quad {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x^2/2 := by
  let g := fun t : ℝ => 1 - t + t^2/2 - exp (-t)
  have hd (t : ℝ) : HasDerivAt g (-1+t+exp (-t)) t := by
    convert ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).add
      (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const (2:ℝ))).sub (hasDerivAt_expNeg t)) using 1
    · funext y
      change 1-y+y^2/2-exp (-y) = (1-y)+(y*y)/2-exp (-y)
      ring
    · simp only [id_eq]
      ring
  have hm : Monotone g := monotone_of_hasDerivAt_nonneg hd (fun t => by
    have h := Real.add_one_le_exp (-t)
    change (0:ℝ) ≤ -1+t+exp (-t)
    linarith only [h])
  have h := hm hx
  change 1 - (0:ℝ) + 0^2/2 - exp (-(0:ℝ)) ≤ 1-x+x^2/2-exp (-x) at h
  norm_num at h
  exact h

theorem exp_grid_step48 : exp (-(1/1024 : ℝ)) ≤ (281200233021440 : ℝ)/2^48 := by
  have h := exp_neg_upper_quad (x := (1/1024 : ℝ)) (by norm_num)
  norm_num at h ⊢
  exact h

#print axioms kernel_peak
#print axioms kernel_left_band
#print axioms kernel_right_band
#print axioms exp_neg_upper_quad
#print axioms exp_grid_step48

noncomputable def scaledKernel (z : ℝ) : ℝ := exp 1 * kernel z

theorem scaled_kernel_peak (z : ℝ) : scaledKernel z ≤ 1 := by
  calc
    scaledKernel z ≤ exp 1 * exp (-1) :=
      mul_le_mul_of_nonneg_left (kernel_peak z) (exp_pos _).le
    _ = 1 := by rw [← exp_add]; norm_num

theorem scaled_kernel_eq (z : ℝ) : scaledKernel z = z * exp (1-z) := by
  unfold scaledKernel kernel
  rw [mul_left_comm, ← exp_add]
  congr 2

theorem scaled_square_check {r a s : ℝ} (hr : r^2 ≤ a) (hs : a*s^2 ≤ 1) :
    r*s ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right hr (sq_nonneg s)
  have ht : (r*s)^2 ≤ 1 := by nlinarith only [h,hs]
  nlinarith only [ht,sq_nonneg (r*s-1)]

#print axioms scaled_kernel_peak
#print axioms scaled_kernel_eq
#print axioms scaled_square_check

end SharpKL
