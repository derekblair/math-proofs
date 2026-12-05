import Mathlib

namespace AgrawalPoissonDensity
open Real Set

private theorem monoIci {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t ≥ 0, 0 ≤ g t) : MonotoneOn f (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun x hx => (h x).continuousAt.continuousWithinAt
  · exact fun x hx => (h x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(h x).deriv]
    exact hg x (interior_subset hx)

theorem upper_density_sq {t : ℝ} (ht : 0 ≤ t) :
    2 * (exp t*t-exp t+1) ≤ exp t*t^2 := by
  let f : ℝ → ℝ := fun x => exp x*x^2 - 2*(exp x*x-exp x+1)
  have h (x : ℝ) : HasDerivAt f (exp x*x^2) x := by
    have he := Real.hasDerivAt_exp x
    have hi := hasDerivAt_id x
    convert (he.mul (hi.pow 2)).sub (((he.mul hi).sub he).add_const 1 |>.const_mul 2) using 1
    all_goals first
      | rfl
      | (funext y; simp [f,id,Pi.pow_apply] <;> ring)
      | (simp [f,id,Pi.pow_apply] <;> ring)
  have hm := monoIci h (fun x _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
  have H := hm (show (0:ℝ) ∈ Ici 0 from by simp) (show t ∈ Ici 0 from ht) ht
  simp [f] at H
  linarith

private theorem evenExpNumerator_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (t-2)*exp t+t+2 := by
  let f : ℝ → ℝ := fun x => (x-2)*exp x+x+2
  let g : ℝ → ℝ := fun x => (x-1)*exp x+1
  have hg (x : ℝ) : HasDerivAt g (x*exp x) x := by
    convert (((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1 using 1
    all_goals simp [g,id] <;> ring
  have hgm := monoIci hg (fun x hx => mul_nonneg hx (exp_pos _).le)
  have hh (x : ℝ) (hx : 0 ≤ x) : 0 ≤ g x := by
    have H := hgm (show (0:ℝ) ∈ Ici 0 from by simp) (show x ∈ Ici 0 from hx) hx
    simpa [g] using H
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    convert ((((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x)).add_const 2 using 1
    all_goals simp [g,id] <;> ring
  have hfm := monoIci hf hh
  have H := hfm (show (0:ℝ) ∈ Ici 0 from by simp) (show t ∈ Ici 0 from ht) ht
  simpa [f] using H

theorem lower_exp_ratio_mono : MonotoneOn (fun t : ℝ => (exp t-1-t)/t^2) (Ioi 0) := by
  let f : ℝ → ℝ := fun t => (exp t-1-t)/t^2
  have h (t : ℝ) (ht : 0 < t) : HasDerivAt f (((t-2)*exp t+t+2)/t^3) t := by
    have hi := hasDerivAt_id t
    have ht2 : t^2 ≠ 0 := pow_ne_zero _ ht.ne'
    convert (((Real.hasDerivAt_exp t).sub_const 1).sub hi).div (hi.pow 2) ht2 using 1
    all_goals first
      | rfl
      | (funext y; simp [f,id,Pi.pow_apply] <;> ring)
      | (dsimp [id]; field_simp [ht.ne'] <;> ring)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(h t ht').deriv]
    exact div_nonneg (evenExpNumerator_nonneg ht'.le) (pow_nonneg ht'.le _)

theorem log_six_lo : (7:ℝ)/4 < log 6 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).2
  have h := Real.exp_bound' (x := (3:ℝ)/4) (by norm_num) (by norm_num) (show 0 < 10 by norm_num)
  have h₁ : exp ((3:ℝ)/4) ≤ 11/5 := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
    linarith
  have h₂ : exp (1:ℝ) ≤ 30/11 := by linarith [Real.exp_one_lt_d9]
  have h₃ := mul_le_mul h₂ h₁ (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 30/11)
  calc
    exp ((7:ℝ)/4) = exp (1+3/4) := by norm_num
    _ = exp 1 * exp (3/4) := Real.exp_add _ _
    _ < 6 := by
      have he : exp (1:ℝ) < 30/11 := by linarith [Real.exp_one_lt_d9]
      have h' := mul_lt_mul_of_pos_right he (Real.exp_pos ((3:ℝ)/4))
      linarith

theorem log_six_hi : log 6 < (9:ℝ)/5 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  have h := Real.sum_le_exp_of_nonneg (x := (9:ℝ)/5) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
  linarith

theorem lower_density_sq {t : ℝ} (ht : 0 < t) (hT : t ≤ log 6) :
    2*(exp t-1-t) ≤ (9/4:ℝ)*t^2 := by
  have hL : 0 < log (6:ℝ) := by linarith [log_six_lo]
  have H := lower_exp_ratio_mono (show t ∈ Ioi 0 from ht)
    (show log (6:ℝ) ∈ Ioi 0 from hL) hT
  change (exp t-1-t)/t^2 ≤ (exp (log 6)-1-log 6)/(log 6)^2 at H
  rw [Real.exp_log (by norm_num : (0:ℝ)<6)] at H
  have hg : (7/4:ℝ)^2 ≤ (log (6:ℝ))^2 :=
    pow_le_pow_left₀ (by norm_num) log_six_lo.le 2
  have hB : ((6:ℝ)-1-log 6)/(log 6)^2 ≤ 9/8 := by
    apply (div_le_iff₀ (sq_pos_of_pos hL)).2
    linarith [log_six_lo]
  have H' := (div_le_iff₀ (sq_pos_of_pos ht)).1 (H.trans hB)
  linarith


noncomputable def poissonDev (q x : ℝ) : ℝ := x * log (x/q) - x + q

theorem poissonRightDensitySq {q x : ℝ} (hq : 0 < q) (hx : q ≤ x) :
    2 * poissonDev q x ≤ x * (log (x/q))^2 := by
  let t : ℝ := log (x/q)
  have hx' : 0 < x := hq.trans_le hx
  have ht : 0 ≤ t := Real.log_nonneg ((one_le_div hq).2 hx)
  have hE : x = q * exp t := by
    dsimp [t]
    rw [Real.exp_log (div_pos hx' hq)]
    field_simp
  change 2*(x*t-x+q) ≤ x*t^2
  rw [hE]
  convert mul_le_mul_of_nonneg_left (upper_density_sq ht) hq.le using 1 <;> ring

theorem poissonLeftDensitySq {q x : ℝ} (hq : 0 < q) (hclip : q/6 ≤ x) (hx : x < q) :
    2 * poissonDev q x ≤ (9/4:ℝ)*x * (log (x/q))^2 := by
  have hx' : 0 < x := (by positivity : 0 < q/6).trans_le hclip
  let t : ℝ := log (q/x)
  have ht : 0 < t := Real.log_pos ((one_lt_div hx').2 hx)
  have hT : t ≤ log 6 := Real.log_le_log (div_pos hq hx') ((div_le_iff₀ hx').2 (by linarith))
  have hLog : log (x/q) = -t := by
    dsimp [t]
    rw [Real.log_div hx'.ne' hq.ne', Real.log_div hq.ne' hx'.ne']
    ring
  have hE : q = x * exp t := by
    dsimp [t]
    rw [Real.exp_log (div_pos hq hx')]
    field_simp
  rw [poissonDev,hLog,hE]
  convert mul_le_mul_of_nonneg_left (lower_density_sq ht hT) hx'.le using 1 <;> ring

theorem poissonDev_one_sixth {q : ℝ} (hq : 0 < q) :
    (8/15:ℝ)*q ≤ poissonDev q (q/6) := by
  have hp : (q/6)/q = (1/6:ℝ) := by field_simp
  rw [poissonDev,hp, Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (6:ℝ) ≠ 0), Real.log_one]
  have hh := mul_le_mul_of_nonneg_right log_six_hi.le hq.le
  linarith

#print axioms poissonRightDensitySq
#print axioms poissonLeftDensitySq
#print axioms poissonDev_one_sixth

#print axioms upper_density_sq
#print axioms lower_exp_ratio_mono
#print axioms log_six_lo
#print axioms log_six_hi
#print axioms lower_density_sq
end AgrawalPoissonDensity
