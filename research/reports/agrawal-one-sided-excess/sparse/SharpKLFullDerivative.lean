import SharpKLMomentConsequence
import SharpKLInwardSmallTilt

namespace SharpKL
open Real Set
open scoped BigOperators

/-- Full binomial KL moment differentiated as the ordinary finite sum,
without an active-sign test. -/
theorem fullKLMoment_hasDerivAt (n : ℕ) (p s : ℝ) :
    HasDerivAt (fullKLMoment n p)
      (∑ k ∈ Finset.range (n+1),
        actualMass n k p*binScore n k p*exp (s*binScore n k p)) s := by
  unfold fullKLMoment
  have h (k : ℕ) (_ : k∈Finset.range (n+1)) :
      HasDerivAt (fun x => actualMass n k p*exp (x*binScore n k p))
        (actualMass n k p*binScore n k p*exp (s*binScore n k p)) s := by
    have hd := (Real.hasDerivAt_exp (s*binScore n k p)).comp s
      ((hasDerivAt_id s).mul_const (binScore n k p))
    convert hd.const_mul (actualMass n k p) using 1
    · rfl
    · ring
  convert HasDerivAt.sum h using 1
  funext x
  simp [Finset.sum_apply]

theorem fullDerivative_fitted {n : ℕ} (hn : 0<n) {p : ℝ}
    (hp : 0<p) (hp' : p<1) (a : ℝ) :
    2*a*sqrt a*deriv (fullKLMoment n p) (1-a)=
      2*sqrt a*(∑ k ∈ Finset.range (n+1),fittedMass n k*kernel (a*binScore n k p)) := by
  rw [(fullKLMoment_hasDerivAt n p (1-a)).deriv]
  have he :
      a*(∑ k ∈ Finset.range (n+1),actualMass n k p*binScore n k p*
        exp ((1-a)*binScore n k p)) =
      ∑ k ∈ Finset.range (n+1),fittedMass n k*kernel (a*binScore n k p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [fitted_tilt_term hn hp hp' a]
    unfold kernel
    simp only [neg_mul]
    ring
  rw [←he]
  ring

theorem fullDerivative_peak {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) :
    2*a*sqrt a*deriv (fullKLMoment n p) (1-a)≤
      2*sqrt a*((∑ k ∈ Finset.range (n+1),fittedMass n k)*exp (-1)) := by
  rw [fullDerivative_fitted hn hp hp']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun k _ =>
    mul_le_mul_of_nonneg_left (kernel_peak _) (by unfold fittedMass; positivity))

/-- A proven regime of the putative stronger two-sided cap: all positive
probabilities at large orders, when the sample-scaled tilt is at most 5/4. -/
theorem fullDerivative_large_order_small_tilt {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a) (hσ : a*(n:ℝ)≤5/4) :
    2*a*sqrt a*deriv (fullKLMoment n p) (1-a)≤2*log 2 := by
  have hN : 0<n := by omega
  have hS := sqrt_le_sqrt hσ
  rw [sqrt_mul ha] at hS
  have hs : sqrt (5/4:ℝ)≤9/8 := by
    apply (sqrt_le_iff).2
    norm_num
  have hh : sqrt a*sqrt (n:ℝ)≤9/8 := hS.trans hs
  have hA : (133/80:ℝ)*(sqrt a*sqrt (n:ℝ))≤1197/640 := by linarith only [hh]
  have he : (2718:ℝ)/1000≤exp 1 := by linarith only [exp_one_gt_d9]
  have hL : (693:ℝ)/1000≤log 2 := by linarith only [log_two_gt_d9]
  have hP : (1197:ℝ)/640≤log 2*exp 1 := by
    have h := mul_le_mul hL he (by norm_num : (0:ℝ)≤2718/1000) (by positivity : 0≤log 2)
    linarith only [h]
  have hExp : exp (-1:ℝ)=(exp 1)⁻¹ := exp_neg _
  calc
    _ ≤ _ := fullDerivative_peak hN hp hp'
    _ ≤ 2*sqrt a*((133/80:ℝ)*sqrt (n:ℝ)*exp (-1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (fitted_mass_sum_large_n hn) (exp_pos _).le) (by positivity)
    _ = 2*((133/80:ℝ)*(sqrt a*sqrt (n:ℝ)))*exp (-1) := by ring
    _ ≤ 2*(log 2*exp 1)*exp (-1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hA.trans hP) (by norm_num)) (exp_pos _).le
    _ = _ := by rw [hExp]; field_simp

#print axioms fullDerivative_fitted
#print axioms fullDerivative_large_order_small_tilt
end SharpKL
