import SharpKLTwoCountOutward

namespace SharpKL
open Real Set

private noncomputable def tiltSquare (D a : ℝ) : ℝ := a^3*exp (-2*D*a)

private theorem tiltSquare_deriv (D a : ℝ) :
    HasDerivAt (tiltSquare D) (a^2*exp (-2*D*a)*(3-2*D*a)) a := by
  have he := (Real.hasDerivAt_exp (-2*D*a)).comp a ((hasDerivAt_id a).const_mul (-2*D))
  have hp := (hasDerivAt_id a).pow 3
  have h := hp.mul he
  convert h using 1
  · rfl
  · change a^2*exp (-2*D*a)*(3-2*D*a) =
      (3:ℝ)*a^(3-1)*1*exp (-2*D*a)+a^3*(exp (-2*D*a)*(-2*D*1))
    norm_num
    ring

private theorem tiltSquare_mono {D : ℝ} (hD : 0≤D) (hD' : D≤3/2) :
    MonotoneOn (tiltSquare D) (Icc 0 1) := by
  have hDiff : Differentiable ℝ (tiltSquare D) := fun a => (tiltSquare_deriv D a).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hDiff.continuous.continuousOn hDiff.differentiableOn
  intro a ha
  rw [(tiltSquare_deriv D a).deriv]
  have h : a ∈ Icc (0:ℝ) 1 := interior_subset ha
  have h0 : 0≤3-2*D*a := by
    have h' := mul_le_mul_of_nonneg_left h.2 hD
    linarith only [hD',h']
  exact mul_nonneg (by positivity) h0

theorem sqrt_a_mul_kernel_le_at_one {D a : ℝ} (hD : 0≤D) (hD' : D≤3/2)
    (ha : 0≤a) (ha' : a≤1) :
    sqrt a*kernel (a*D) ≤ kernel D := by
  have h := tiltSquare_mono hD hD' (show a ∈ Icc (0:ℝ) 1 from ⟨ha,ha'⟩)
    (right_mem_Icc.mpr (by norm_num)) ha'
  have hid (x : ℝ) (hx : 0≤x) :
      (sqrt x*kernel (x*D))^2 = D^2*tiltSquare D x := by
    unfold kernel tiltSquare
    rw [mul_pow,sq_sqrt hx,mul_pow]
    have hE : exp (-(x*D))^2 = exp (-2*D*x) := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hE]
    ring
  have hb := mul_le_mul_of_nonneg_left h (sq_nonneg D)
  rw [←hid a ha,←hid 1 (by positivity),Real.sqrt_one,one_mul,one_mul] at hb
  have hn : 0≤kernel D := by unfold kernel; positivity
  apply nonneg_le_nonneg_of_sq_le_sq hn
  simpa only [pow_two] using hb

private theorem score_nonneg_at_active_mean {n k : ℕ} (hn : 0<n) (hk : k≤n)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (h : (n:ℝ)*p≤k) :
    0≤binScore n k p :=
  binScore_nonneg_signed hn hk hp hp' h

theorem two_count_tilt_reduce_to_one {n : ℕ} (hn : 2≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (hq : (n:ℝ)*(1-p)≤2) (hq1 : 1≤(n:ℝ)*(1-p))
    (ha : 0≤a) (ha' : a≤1)
    (h0 : binScore n n p≤3/2) (h1 : binScore n (n-1) p≤3/2) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤
      2*deriv (signedMoment n p) 0 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hMean0 : (n:ℝ)*p≤(n:ℝ) := by linarith only [mul_le_mul_of_nonneg_left hp'.le hnR.le]
  have h1R : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have hMean1 : (n:ℝ)*p≤((n-1:ℕ):ℝ) := by rw [h1R]; linarith only [hq1]
  have h0p := score_nonneg_at_active_mean (by omega : 0<n) le_rfl hp hp' hMean0
  have h1p := score_nonneg_at_active_mean (by omega : 0<n) (Nat.sub_le n 1) hp hp' hMean1
  have hx := sqrt_a_mul_kernel_le_at_one h0p h0 ha ha'
  have hy := sqrt_a_mul_kernel_le_at_one h1p h1 ha ha'
  have hf : 0≤fittedMass n (n-1) := by unfold fittedMass; positivity
  rw [two_count_outward_ungated hn hp hp' hq hq1]
  have he := two_count_outward_ungated (a:=1) hn hp hp' hq hq1
  simp only [sqrt_one,mul_one,one_mul,sub_self] at he
  rw [he]
  calc
    _ = 2*(sqrt a*kernel (a*binScore n n p) +
        fittedMass n (n-1)*(sqrt a*kernel (a*binScore n (n-1) p))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add hx (mul_le_mul_of_nonneg_left hy hf)) (by norm_num)

#print axioms sqrt_a_mul_kernel_le_at_one
#print axioms two_count_tilt_reduce_to_one
end SharpKL
