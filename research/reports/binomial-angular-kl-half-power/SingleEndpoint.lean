import Mathlib

namespace BinomialAngularKL
open Real

/-- Sharp scalar excess for one tilted endpoint. -/
theorem one_endpoint_excess {a b : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hb : 0 ≤ b) :
    b^a-b ≤ (1-a)*a^(a/(1-a)) := by
  have h₀ : 0 < 1-a := sub_pos.mpr ha₁
  let y := a^(1/(1-a))
  have hy : 0 < y := rpow_pos_of_pos ha _
  have H := geom_mean_le_arith_mean2_weighted ha.le h₀.le hb hy.le
    (show a+(1-a)=1 by ring)
  have hy1 : y^(1-a)=a := by
    dsimp [y]
    rw [← rpow_mul ha.le, div_mul_cancel₀ _ h₀.ne', rpow_one]
  have hyA : y = a*a^(a/(1-a)) := by
    dsimp [y]
    rw [show 1/(1-a)=1+a/(1-a) by field_simp; ring, rpow_add ha, rpow_one]
  rw [hy1,hyA] at H
  have H' : a*(b^a-b) ≤ a*((1-a)*a^(a/(1-a))) := by nlinarith
  exact (mul_le_mul_iff_right₀ ha).mp H'

/-- A single tilted endpoint obeys the one-sided conjectural moment bound for every tilt. -/
theorem one_endpoint_mgf {a b : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) :
    1-b+b^a ≤ 1/√a := by
  rcases lt_or_eq_of_le ha₁ with h | rfl
  · have hr : 0 < 1-a := sub_pos.mpr h
    have hp : 0 < √a := sqrt_pos.2 ha
    have hs : √a ≤ 1 := (sqrt_le_left (by norm_num)).2 (by simpa using h.le)
    have hpow : a^(a/(1-a)) ≤ exp (-a) := by
      rw [rpow_def_of_pos ha, exp_le_exp]
      have hlog := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos ha) (div_nonneg ha.le hr.le)
      refine hlog.trans_eq ?_
      field_simp [hr.ne']
      ring
    have hexp : √a*(1+√a) ≤ exp a := by
      have hEq := sq_sqrt ha.le
      linarith [add_one_le_exp a, show √a*(1+√a)=√a+a by nlinarith]
    have hnum : exp (-a)*(√a*(1+√a)) ≤ 1 := by
      calc
        _ ≤ exp (-a)*exp a := mul_le_mul_of_nonneg_left hexp (exp_nonneg _)
        _ = _ := by rw [← exp_add]; simp
    have hh := mul_le_mul_of_nonneg_left hnum (sub_nonneg.mpr hs)
    have hEq : (1-√a)*(exp (-a)*(√a*(1+√a)))=(1-a)*exp (-a)*√a := by
      calc
        _ = (1-(√a)^2)*exp (-a)*√a := by ring
        _ = _ := by rw [sq_sqrt ha.le]
    rw [hEq] at hh
    have hfin : (1-a)*exp (-a) ≤ 1/√a-1 := by
      have hh' : ((1-a)*exp (-a)+1)*√a ≤ 1 := by nlinarith
      have H := (le_div_iff₀ hp).mpr hh'
      linarith
    have H := (one_endpoint_excess ha h hb).trans
      ((mul_le_mul_of_nonneg_left hpow hr.le).trans hfin)
    linarith
  · simp [rpow_one]

#print axioms one_endpoint_excess
#print axioms one_endpoint_mgf
end BinomialAngularKL
