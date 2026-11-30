namespace AgrawalIV1
open Real Set MeasureTheory
open scoped BigOperators

namespace JointTaylor
open ExactPoly

def core12 : List ℤ := [27720,-9240,-2310,-924,-462,-264,-165,-110,-77,-56,-252]

def core12Power : ℕ → List ℤ
  | 0 => [1]
  | j+1 => ExactPoly.mul (core12Power j) core12

theorem core12Power_eval (j : ℕ) (t : ℝ) :
    eval (core12Power j) t = (eval core12 t)^j := by
  induction j with
  | zero => norm_num [core12Power,eval]
  | succ j ih => rw [core12Power,eval_mul,ih,pow_succ]

theorem degree12_eval (t : ℝ) :
    angularPoly 8 t = t^2*eval core12 t/13860 := by
  rw [angularPoly_twelve_expr]
  norm_num [core12,eval]
  ring

private theorem degree12_continuous : Continuous (angularPoly 8) := by
  have he : angularPoly 8 = fun t : ℝ =>
      2*t^2-(2/3)*t^3-(1/6)*t^4-(1/15)*t^5-(1/30)*t^6-
      (2/105)*t^7-(1/84)*t^8-(1/126)*t^9-(1/180)*t^10-
      (2/495)*t^11-(1/55)*t^12 := funext angularPoly_twelve_expr
  rw [he]
  fun_prop

def moment12 (j : ℕ) : ℚ :=
  (((core12Power j).zipIdx (2*j)).map (fun (c,i) => (c:ℚ)/((i:ℚ)+1))).sum / 13860^j

private theorem real_weighted_sum_cast (L : List (ℤ×ℕ)) :
    (((L.map (fun (c,i) => (c:ℚ)/((i:ℚ)+1))).sum:ℚ):ℝ) =
      (L.map (fun (c,i) => (c:ℝ)/((i:ℝ)+1))).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rcases a with ⟨c,i⟩; simp [ih]

theorem moment12_correct (j : ℕ) :
    (moment12 j:ℝ) = ∫ t in (0:ℝ)..1, (angularPoly 8 t)^j := by
  have he (t : ℝ) : (angularPoly 8 t)^j =
      (13860:ℝ)⁻¹^j*(t^(2*j)*eval (core12Power j) t) := by
    rw [degree12_eval,core12Power_eval,div_pow,mul_pow,pow_mul,inv_pow,div_eq_mul_inv]
    ring
  simp only [he]
  rw [intervalIntegral.integral_const_mul,integral_eval_weighted]
  unfold moment12
  rw [Rat.cast_div,Rat.cast_pow,real_weighted_sum_cast]
  simp [div_eq_mul_inv,inv_pow,mul_comm]

def polynomialBound12 (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 9, (-1:ℚ)^j*z^j*moment12 j/(j.factorial:ℚ)

noncomputable def realPolynomialBound12 (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 9, (-1:ℝ)^j*z^j*(moment12 j:ℝ)/(j.factorial:ℝ)

theorem cast_polynomialBound12 (z : ℚ) :
    (polynomialBound12 z:ℝ)=realPolynomialBound12 (z:ℝ) := by
  simp [polynomialBound12,realPolynomialBound12]

theorem integrate_trunc12 (z : ℝ) :
    (∫ t in (0:ℝ)..1, negExpTrunc 8 (z*angularPoly 8 t)) = realPolynomialBound12 z := by
  unfold negExpTrunc realPolynomialBound12
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    have he (t : ℝ) : (-1:ℝ)^j*(z*angularPoly 8 t)^j/(j.factorial:ℝ) =
        ((-1:ℝ)^j*z^j/(j.factorial:ℝ))*(angularPoly 8 t)^j := by rw [mul_pow]; ring
    simp only [he]
    rw [intervalIntegral.integral_const_mul,←moment12_correct]
    ring
  · intro j hj
    have hc : Continuous (angularPoly 8) := degree12_continuous
    exact (show Continuous (fun t : ℝ => (-1:ℝ)^j*(z*angularPoly 8 t)^j/(j.factorial:ℝ))
      by fun_prop).intervalIntegrable _ _

theorem local_kernel_bound {l u r : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hur : u ≤ r) :
    angularKernelIntegral u ≤ sqrt (2/π)*r*realPolynomialBound12 (l^2) := by
  let f := fun v : ℝ => exp (-(u^2*angularPoissonH v))
  let g := fun t : ℝ => negExpTrunc 8 (l^2*angularPoly 8 t)
  have hH : Continuous angularPoissonH := by
    have he : angularPoissonH = fun v => 1-v^2+2*v*(v*log v) := by
      funext v
      unfold angularPoissonH
      ring
    rw [he]
    have hc : Continuous (fun v : ℝ => v*log v) := continuous_mul_log
    fun_prop
  have hQ : Continuous (angularPoly 8) := degree12_continuous
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g,negExpTrunc]; fun_prop
  have H : (∫ v in (0:ℝ)..1, f v) ≤ ∫ v in (0:ℝ)..1, g (1-v) := by
    apply intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _)
      ((hg.comp (by fun_prop : Continuous (fun v : ℝ => 1-v))).intervalIntegrable _ _)
    intro v hv
    have ht : 0 ≤ 1-v := sub_nonneg.2 hv.2
    have ht' : 1-v ≤ 1 := by linarith [hv.1]
    have hQ0 : 0 ≤ angularPoly 8 (1-v) := (angularQuartic_bounds ht ht').1.trans
      (angularQuartic_le_angularPoly 8 ht ht')
    have hh : l^2*angularPoly 8 (1-v) ≤ u^2*angularPoissonH v :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hlu 2) hQ0).trans
        (mul_le_mul_of_nonneg_left (angularPoly_minorant 8 hv.1 hv.2) (sq_nonneg u))
    exact (exp_le_exp.mpr (neg_le_neg hh)).trans
      (exp_neg_le_even_trunc (mul_nonneg (sq_nonneg l) hQ0) (by decide))
  rw [intervalIntegral.integral_comp_sub_left g 1,sub_self,sub_zero] at H
  have hG : (∫ t in (0:ℝ)..1, g t) = realPolynomialBound12 (l^2) := integrate_trunc12 (l^2)
  rw [hG] at H
  have hF0 : 0 ≤ ∫ v in (0:ℝ)..1, f v :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => exp_nonneg _)
  have hu := hl.trans hlu
  have hI0 := hF0.trans H
  unfold angularKernelIntegral
  exact (mul_le_mul_of_nonneg_left H (show 0 ≤ sqrt (2/π)*u by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hur (sqrt_nonneg _)) hI0)

#print axioms moment12_correct
#print axioms cast_polynomialBound12
#print axioms local_kernel_bound
end JointTaylor
end AgrawalIV1
