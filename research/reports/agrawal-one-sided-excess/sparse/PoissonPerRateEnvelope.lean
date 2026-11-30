import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AgrawalPoissonCore
open Real
noncomputable def weight (l x : ℝ) := 1/sqrt (2*π*max l x)
end AgrawalPoissonCore

namespace AgrawalPoissonCore
open Real

theorem tail_scalar_at_threshold {q a S : ℝ}
    (hs : 0 < S) (hq : S^2 ≤ q) (ha : 1/(2*S^2) ≤ (8/15:ℝ)*a) :
    (1+(5/6:ℝ)*sqrt q)*exp (-(8/15:ℝ)*a*q) ≤
      (1+(5/6:ℝ)*S)*exp (-(8/15:ℝ)*a*S^2) := by
  have hS2 : 0 < 2*S^2 := by positivity
  let t := (q-S^2)/(2*S^2)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq) hS2.le
  have hq0 := (sq_nonneg S).trans hq
  have hh : sqrt q ≤ S*(1+t) := by
    have hh' : 2*S*sqrt q ≤ q+S^2 := by
      nlinarith [sq_nonneg (sqrt q-S),Real.sq_sqrt hq0]
    dsimp [t]
    have E : S*(1+(q-S^2)/(2*S^2))=(q+S^2)/(2*S) := by field_simp [hs.ne']; ring
    rw [E]
    exact (le_div_iff₀ (show 0 < 2*S by positivity)).2 (by nlinarith)
  have hsize : 1+(5/6:ℝ)*sqrt q ≤ (1+(5/6:ℝ)*S)*(1+t) := by
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (5/6:ℝ) by norm_num)]
  have hsize' : 1+(5/6:ℝ)*sqrt q ≤ (1+(5/6:ℝ)*S)*exp t :=
    hsize.trans (mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp t) (by positivity))
  have hEx : t + (-(8/15:ℝ)*a*q) ≤ -(8/15:ℝ)*a*S^2 := by
    have h := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hq)
    have hE : (1/(2*S^2))*(q-S^2)=t := by dsimp [t]; ring
    rw [hE] at h
    linarith
  calc
    _ ≤ ((1+(5/6:ℝ)*S)*exp t)*exp (-(8/15:ℝ)*a*q) :=
      mul_le_mul_of_nonneg_right hsize' (Real.exp_pos _).le
    _ = (1+(5/6:ℝ)*S)*exp (t+(-(8/15:ℝ)*a*q)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEx) (by positivity)

theorem lower_weight_at_threshold {q S : ℝ} (hs : 0 < S) (hq : S^2 ≤ q) :
    weight (q/6) (q/6) ≤ 1/S := by
  have hq0 : 0 < q := (sq_pos_of_pos hs).trans_le hq
  have hS : S^2 ≤ 2*π*(q/6) := by
    nlinarith [Real.pi_gt_three,mul_nonneg hq0.le (sub_nonneg.mpr Real.pi_gt_three.le)]
  have hR : S ≤ sqrt (2*π*(q/6)) :=
    (Real.le_sqrt hs.le (by positivity)).2 hS
  unfold weight
  rw [max_self]
  exact one_div_le_one_div_of_le hs hR

#print axioms tail_scalar_at_threshold
#print axioms lower_weight_at_threshold
end AgrawalPoissonCore
