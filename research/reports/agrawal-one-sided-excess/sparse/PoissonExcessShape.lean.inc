
namespace AgrawalPoissonShape
open Real Set

noncomputable def excess (a d : ℝ) := exp (-a*d)-exp (-d)
noncomputable def peak (a : ℝ) := -log a/(1-a)

theorem peak_mul {a : ℝ} (ha : a < 1) : (1-a)*peak a = -log a := by
  unfold peak
  field_simp [ne_of_gt (sub_pos.mpr ha)]

theorem excess_hasDerivAt (a d : ℝ) :
    HasDerivAt (excess a) (exp (-d) - a*exp (-a*d)) d := by
  have H := (((hasDerivAt_id d).const_mul (-a)).exp).sub ((hasDerivAt_id d).neg.exp)
  convert H using 1
  all_goals first
    | (funext x; change (exp (-a*x)-exp (-x)) = (exp (-a*x)-exp (-x)); rfl)
    | (simp [excess,id] <;> ring)

theorem excess_mono_antitone {a : ℝ} (ha : 0 < a) (h₁ : a < 1) :
    MonotoneOn (excess a) (Iic (peak a)) ∧ AntitoneOn (excess a) (Ici (peak a)) := by
  have hs := sub_pos.mpr h₁
  have hp := peak_mul h₁
  have hd₁ (d : ℝ) (h : d ≤ peak a) : a*exp (-a*d) ≤ exp (-d) := by
    have H := mul_le_mul_of_nonneg_left h hs.le
    have h' : log a ≤ -(1-a)*d := by linarith
    have E := exp_le_exp.mpr h'
    rw [exp_log ha] at E
    have F := mul_le_mul_of_nonneg_right E (exp_pos (-a*d)).le
    rw [← exp_add,show -(1-a)*d + -a*d = -d by ring] at F
    exact F
  have hd₂ (d : ℝ) (h : peak a ≤ d) : exp (-d) ≤ a*exp (-a*d) := by
    have H := mul_le_mul_of_nonneg_left h hs.le
    have h' : -(1-a)*d ≤ log a := by linarith
    have E := exp_le_exp.mpr h'
    rw [exp_log ha] at E
    have F := mul_le_mul_of_nonneg_right E (exp_pos (-a*d)).le
    rw [← exp_add,show -(1-a)*d + -a*d = -d by ring] at F
    exact F
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact fun x hx => (excess_hasDerivAt a x).continuousAt.continuousWithinAt
    · exact fun x hx => (excess_hasDerivAt a x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(excess_hasDerivAt a x).deriv]
      have hx' : x ∈ Iic (peak a) := interior_subset hx
      exact sub_nonneg.mpr (hd₁ x (mem_Iic.1 hx'))
  · apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (excess_hasDerivAt a x).continuousAt.continuousWithinAt
    · exact fun x hx => (excess_hasDerivAt a x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(excess_hasDerivAt a x).deriv]
      have hx' : x ∈ Ici (peak a) := interior_subset hx
      exact sub_nonpos.mpr (hd₂ x (mem_Ici.1 hx'))

theorem excess_peak_value {a : ℝ} (ha : 0 < a) (h₁ : a < 1) (d : ℝ) :
    excess a d ≤ (1-a)*exp (-a*peak a) := by
  obtain ⟨inc,dec⟩ := excess_mono_antitone ha h₁
  have hmax : excess a d ≤ excess a (peak a) := by
    rcases le_total d (peak a) with h|h
    · exact inc (mem_Iic.mpr h) (mem_Iic.mpr le_rfl) h
    · exact dec (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  have HE : exp (-peak a) = a*exp (-a*peak a) := by
    have E := Real.exp_add (log a) (-a*peak a)
    have L : log a + -a*peak a = -peak a := by linarith [peak_mul h₁]
    rwa [L,exp_log ha] at E
  unfold excess at hmax
  rw [HE] at hmax
  unfold excess
  linarith
#print axioms excess_mono_antitone
#print axioms excess_peak_value

theorem excess_nonneg {a d : ℝ} (ha : a ≤ 1) (hd : 0 ≤ d) :
    0 ≤ excess a d := by
  unfold excess
  exact sub_nonneg.mpr (Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hd]))

theorem excess_le_one_sub {a : ℝ} (ha : 0 < a) (h₁ : a < 1) (d : ℝ) :
    excess a d ≤ 1-a := by
  have hL := Real.log_nonpos ha.le h₁.le
  have hp : 0 ≤ peak a := div_nonneg (neg_nonneg.mpr hL) (sub_pos.mpr h₁).le
  have hE : exp (-a*peak a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le hp])
  have H := mul_le_mul_of_nonneg_left hE (sub_pos.mpr h₁).le
  simpa using (excess_peak_value ha h₁ d).trans H

theorem excess_le_scalar_first {a : ℝ} (ha : 0 < a) (h₁ : a < 1) (d : ℝ) :
    excess a d ≤ (1-a)*(1/(1+a+a^2/2)) := by
  have hp : 1 ≤ peak a := by
    unfold peak
    apply (le_div_iff₀ (sub_pos.mpr h₁)).2
    linarith [Real.log_le_sub_one_of_pos ha]
  have H : exp (-a*peak a) ≤ exp (-a) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hp)])
  have hE := Real.sum_le_exp_of_nonneg ha.le 3
  have hE' : 1+a+a^2/2 ≤ exp a := by
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at hE
    linarith
  have hP : (0:ℝ) < 1+a+a^2/2 := by positivity
  have hInv := (inv_le_inv₀ (Real.exp_pos a) hP).2 hE'
  have hInv' : exp (-a) ≤ 1/(1+a+a^2/2) := by rwa [Real.exp_neg,one_div]
  exact (excess_peak_value ha h₁ d).trans
    (mul_le_mul_of_nonneg_left (H.trans hInv') (sub_pos.mpr h₁).le)

theorem excess_le_scalar_second {a d : ℝ} (ha : 0 < a) (h₁ : a < 1) (hd : 0 ≤ d) :
    excess a d ≤ (1-a)*(10/(27*a)) := by
  have hg : excess a d = exp (-a*d)*(1-exp (-(1-a)*d)) := by
    unfold excess
    rw [mul_sub,mul_one,←Real.exp_add, show -a*d+ -(1-a)*d = -d by ring]
  have hlin : 1-exp (-(1-a)*d) ≤ (1-a)*d := by
    linarith [Real.add_one_le_exp (-(1-a)*d)]
  have hb : a*d*exp (-(a*d)) ≤ exp (-1) := by
    have H : a*d ≤ exp (a*d-1) := by linarith [Real.add_one_le_exp (a*d-1)]
    have M := mul_le_mul_of_nonneg_right H (Real.exp_pos (-(a*d))).le
    rwa [←Real.exp_add,show a*d-1+ -(a*d) = -1 by ring] at M
  have he : exp (-1) ≤ 10/27 := by
    rw [Real.exp_neg,show (10/27:ℝ)=(27/10:ℝ)⁻¹ by norm_num]
    apply (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).2
    linarith [Real.exp_one_gt_d9]
  calc
    _ ≤ exp (-a*d)*((1-a)*d) := by rw [hg]; exact mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
    _ = ((1-a)/a)*(a*d*exp (-(a*d))) := by
      rw [show -a*d = -(a*d) by ring]
      field_simp [ha.ne'] <;> ring
    _ ≤ ((1-a)/a)*(10/27) := mul_le_mul_of_nonneg_left (hb.trans he)
      (div_nonneg (sub_pos.mpr h₁).le ha.le)
    _ = _ := by ring

theorem excess_le_scalar {a d : ℝ} (ha : 0 < a) (h₁ : a < 1) (hd : 0 ≤ d) :
    excess a d ≤ (1-a)* min (1/(1+a+a^2/2)) (10/(27*a)) := by
  by_cases h : 1/(1+a+a^2/2) ≤ 10/(27*a)
  · rw [min_eq_left h]; exact excess_le_scalar_first ha h₁ d
  · rw [min_eq_right (le_of_not_ge h)]; exact excess_le_scalar_second ha h₁ hd

#print axioms excess_le_one_sub
#print axioms excess_le_scalar
end AgrawalPoissonShape
