
open Real Set MeasureTheory intervalIntegral

namespace AgrawalIV1

noncomputable def gaussianMoment (j : ℕ) (c x : ℝ) : ℝ :=
  x^j * exp (-c*x^2)

noncomputable def positiveGaussianMoment (j : ℕ) (c x : ℝ) : ℝ :=
  gaussianMoment j c (max 0 x)

private theorem gaussianExp_hasDerivAt (c x : ℝ) :
    HasDerivAt (fun v => exp (-c*v^2)) ((-2*c*x)*exp (-c*x^2)) x := by
  convert (((hasDerivAt_id x).pow 2).const_mul (-c)).exp using 1
  · rfl
  · simp [id_eq]
    ring

private theorem gaussianMoment_hasDerivAt (j : ℕ) (c x : ℝ) :
    HasDerivAt (gaussianMoment (j+1) c)
      (x^j*((j:ℝ)+1-2*c*x^2)*exp (-c*x^2)) x := by
  convert (((hasDerivAt_id x).pow (j+1)).mul (gaussianExp_hasDerivAt c x)) using 1
  · rfl
  · simp [id_eq, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- The truncated polynomial Gaussian rises to its unique positive mode,
then falls; the proof also identifies its exact peak. -/
theorem positiveGaussianMoment_shape (j : ℕ) {c : ℝ} (hc : 0 < c) :
    let m := sqrt (((j:ℝ)+1)/(2*c))
    MonotoneOn (positiveGaussianMoment (j+1) c) (Iic m) ∧
      AntitoneOn (positiveGaussianMoment (j+1) c) (Ici m) ∧
      (∀ x, positiveGaussianMoment (j+1) c x ≤ m^(j+1)*exp (-((j:ℝ)+1)/2)) := by
  let m := sqrt (((j:ℝ)+1)/(2*c))
  have hm0 : 0 ≤ m := sqrt_nonneg _
  have hm2 : m^2 = ((j:ℝ)+1)/(2*c) := sq_sqrt (by positivity)
  have hEq : 2*c*m^2 = (j:ℝ)+1 := by rw [hm2]; field_simp
  have hD := gaussianMoment_hasDerivAt j c
  have hDiff : Differentiable ℝ (gaussianMoment (j+1) c) := fun x => (hD x).differentiableAt
  have hmon : MonotoneOn (gaussianMoment (j+1) c) (Icc 0 m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 m)
      hDiff.continuous.continuousOn hDiff.differentiableOn
    intro x hx
    have h := show x ∈ Icc 0 m from interior_subset hx
    have hp : x^2 ≤ m^2 := pow_le_pow_left₀ h.1 h.2 _
    have hd : 0 ≤ (j:ℝ)+1-2*c*x^2 := by
      linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*c by positivity)]
    rw [(hD x).deriv]
    exact mul_nonneg (mul_nonneg (pow_nonneg h.1 _) hd) (exp_nonneg _)
  have hanti : AntitoneOn (gaussianMoment (j+1) c) (Ici m) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici m)
      hDiff.continuous.continuousOn hDiff.differentiableOn
    intro x hx
    have h : m ≤ x := show x ∈ Ici m from interior_subset hx
    have hp : m^2 ≤ x^2 := pow_le_pow_left₀ hm0 h _
    have hd : (j:ℝ)+1-2*c*x^2 ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*c by positivity)]
    rw [(hD x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hm0.trans h) _) hd) (exp_nonneg _)
  have hL : MonotoneOn (positiveGaussianMoment (j+1) c) (Iic m) := by
    intro x hx y hy hxy
    exact hmon ⟨le_max_left _ _,max_le hm0 hx⟩ ⟨le_max_left _ _,max_le hm0 hy⟩
      (max_le_max_left 0 hxy)
  have hR : AntitoneOn (positiveGaussianMoment (j+1) c) (Ici m) := by
    intro x hx y hy hxy
    simpa [positiveGaussianMoment,max_eq_right (hm0.trans hx),max_eq_right (hm0.trans hy)]
      using hanti hx hy hxy
  refine ⟨hL,hR,?_⟩
  intro x
  have hpk : positiveGaussianMoment (j+1) c m =
      m^(j+1)*exp (-((j:ℝ)+1)/2) := by
    unfold positiveGaussianMoment gaussianMoment
    rw [max_eq_right hm0, show -c*m^2 = -((j:ℝ)+1)/2 by linarith]
  rw [← hpk]
  rcases le_total x m with h | h
  · exact hL h (mem_Iic.mpr le_rfl) h
  · exact hR (mem_Ici.mpr le_rfl) h h

theorem positiveGaussianMoment_continuous (j : ℕ) (c : ℝ) :
    Continuous (positiveGaussianMoment j c) := by
  unfold positiveGaussianMoment gaussianMoment
  fun_prop

theorem positiveGaussianMoment_nonneg (j : ℕ) (c x : ℝ) :
    0 ≤ positiveGaussianMoment j c x := by
  unfold positiveGaussianMoment gaussianMoment
  exact mul_nonneg (pow_nonneg (le_max_left _ _) _) (exp_nonneg _)

private theorem positiveMoment_interval_zero {j : ℕ} {c a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ 0) : (∫ x in a..b, positiveGaussianMoment (j+1) c x) = 0 := by
  have h : (∫ x in a..b, positiveGaussianMoment (j+1) c x) = ∫ _x in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp [positiveGaussianMoment,gaussianMoment,max_eq_left (hx.2.trans hb)]
  simpa using h

private theorem positiveMoment_interval_of_primitive {j : ℕ} {c a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) {F : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt F (gaussianMoment (j+1) c x) x)
    (hF : ∀ x ≥ 0, F x ≤ 0) (hF0 : F 0 = -M) :
    (∫ x in a..b, positiveGaussianMoment (j+1) c x) ≤ M := by
  by_cases hb : b ≤ 0
  · rw [positiveMoment_interval_zero hab hb]
    exact hM
  have hb0 : 0 ≤ b := le_of_lt (lt_of_not_ge hb)
  have hcont := positiveGaussianMoment_continuous (j+1) c
  have hpos (x : ℝ) := positiveGaussianMoment_nonneg (j+1) c x
  have H : (∫ x in 0..b, positiveGaussianMoment (j+1) c x) ≤ M := by
    have hcongr : (∫ x in 0..b, positiveGaussianMoment (j+1) c x) =
        ∫ x in 0..b, gaussianMoment (j+1) c x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hb0] at hx
      simp [positiveGaussianMoment,max_eq_right hx.1]
    rw [hcongr,integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
      ((show Continuous (gaussianMoment (j+1) c) by unfold gaussianMoment; fun_prop).intervalIntegrable _ _),
      hF0]
    linarith [hF b hb0]
  rcases le_total a 0 with ha | ha
  · have h := integral_add_adjacent_intervals (μ:=volume)
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)
    rw [positiveMoment_interval_zero ha le_rfl,zero_add] at h
    rw [← h]
    exact H
  · have h := integral_add_adjacent_intervals (μ:=volume)
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)
    have hnon : 0 ≤ ∫ x in 0..a, positiveGaussianMoment (j+1) c x :=
      intervalIntegral.integral_nonneg ha (fun x _ => hpos x)
    linarith only [h,H,hnon]

/-- First moment bound on every oriented interval with ordered endpoints. -/
theorem positiveMoment_one_integral_le {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    (∫ x in a..b, positiveGaussianMoment 1 c x) ≤ 1/(2*c) := by
  let F : ℝ → ℝ := fun x => -exp (-c*x^2)/(2*c)
  apply positiveMoment_interval_of_primitive (j:=0) hab (by positivity) (F:=F)
  · intro x
    convert ((gaussianExp_hasDerivAt c x).neg.div_const (2*c)) using 1
    simp [gaussianMoment]
    field_simp
    <;> ring
  · intro x hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_nonneg _)) (by positivity)
  · simp [F,neg_div]

/-- Third moment bound on every oriented interval with ordered endpoints. -/
theorem positiveMoment_three_integral_le {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    (∫ x in a..b, positiveGaussianMoment 3 c x) ≤ 1/(2*c^2) := by
  let F : ℝ → ℝ := fun x => -(1+c*x^2)*exp (-c*x^2)/(2*c^2)
  apply positiveMoment_interval_of_primitive (j:=2) hab (by positivity) (F:=F)
  · intro x
    have hp := (((hasDerivAt_id x).pow 2).const_mul c).const_add 1
    convert (hp.neg.mul (gaussianExp_hasDerivAt c x)).div_const (2*c^2) using 1
    · rfl
    · simp [gaussianMoment,id_eq]
      field_simp
      <;> ring
  · intro x hx
    have hn : 0 ≤ 1+c*x^2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (exp_nonneg _)) (by positivity)
  · simp [F,neg_div]

private theorem sqrt_rate_mode {b c j : ℝ} (hb : 0 < b) (hc : 0 < c) :
    sqrt b * sqrt (j/(b*c)) = sqrt (j/c) := by
  rw [← sqrt_mul hb.le]
  congr 1
  field_simp

/-- Peak constants in the normal-regime proof, with the scale sqrt(b) extracted. -/
theorem normalCorrection_peak_one {b : ℝ} (hb : 0 < b) (x : ℝ) :
    sqrt b * positiveGaussianMoment 1 (b/2) x ≤ 1 := by
  have h := (positiveGaussianMoment_shape 0 (c:=b/2) (by positivity)).2.2 x
  simp only [Nat.cast_zero, zero_add, pow_one] at h
  refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg b)).trans ?_
  rw [← mul_assoc, show 2*(b/2) = b*1 by ring,
    sqrt_rate_mode hb (by norm_num : (0:ℝ) < 1)]
  simp only [div_one, sqrt_one, one_mul]
  exact exp_le_one_iff.mpr (by norm_num)

theorem normalCorrection_peak_linear {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (1/12)*sqrt b * positiveGaussianMoment 1 (3*b/8) x ≤ 1/6 := by
  have h := (positiveGaussianMoment_shape 0 (c:=3*b/8) (by positivity)).2.2 x
  simp only [Nat.cast_zero, zero_add, pow_one] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1/12)*sqrt b)).trans ?_
  rw [show 2*(3*b/8) = b*(3/4) by ring]
  rw [show (1/12)*sqrt b*(sqrt (1/(b*(3/4)))*exp (-1/2)) =
    (1/12)*(sqrt b*sqrt (1/(b*(3/4))))*exp (-1/2) by ring,
    sqrt_rate_mode hb (by norm_num : (0:ℝ) < 3/4)]
  have hs : sqrt (1/(3/4):ℝ) ≤ 2 := by
    rw [← Real.sqrt_sq (show 0 ≤ (2:ℝ) by norm_num)]
    exact sqrt_le_sqrt (by norm_num)
  have he : exp (-(1:ℝ)/2) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  nlinarith [mul_le_mul hs he (exp_nonneg _) (show 0 ≤ (2:ℝ) by norm_num)]

theorem normalCorrection_peak_cubic {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (b/2)*sqrt b * positiveGaussianMoment 3 (3*b/8) x ≤ 1 := by
  have h := (positiveGaussianMoment_shape 2 (c:=3*b/8) (by positivity)).2.2 x
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.cast_add, Nat.cast_one] at h
  let m := sqrt (3/(2*(3*b/8)))
  have hm : sqrt b*m = 2 := by
    dsimp [m]
    rw [show 2*(3*b/8)=b*(3/4) by ring,
      sqrt_rate_mode hb (by norm_num : (0:ℝ) < 3/4)]
    rw [show (3/(3/4):ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hsc : (b/2)*sqrt b*m^3 = 4 := by
    calc
      (b/2)*sqrt b*m^3 = (sqrt b*m)^3/2 := by
        rw [show (sqrt b*m)^3 = (sqrt b)^2*sqrt b*m^3 by ring,
          sq_sqrt hb.le]
        ring
      _ = _ := by rw [hm]; norm_num
  have hExp : 4 ≤ exp (3/2:ℝ) := by
    have hE := Real.sum_le_exp_of_nonneg (show 0 ≤ (3/2:ℝ) by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hE
    linarith
  have he : exp (-(3/2:ℝ)) ≤ 1/4 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hExp
  have h' : positiveGaussianMoment 3 (3*b/8) x ≤ m^3 * exp (-(3/2:ℝ)) := by
    simpa [m, show -(2+1:ℝ)/2= -(3/2) by norm_num] using h
  have h'' := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ b/2*sqrt b)
  rw [← mul_assoc,hsc] at h''
  linarith

/-- Reflecting a finite uniform grid only changes its initial node. -/
theorem reflected_lattice_sum (f : ℝ → ℝ) (a h : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), f (-(a+(i:ℝ)*h))) =
      ∑ i ∈ Finset.range (n+1), f (-a-(n:ℝ)*h+(i:ℝ)*h) := by
  calc
    _ = ∑ i ∈ Finset.range (n+1), f (-(a+(((n+1-1-i):ℕ):ℝ)*h)) :=
      (Finset.sum_range_reflect (fun i => f (-(a+(i:ℝ)*h))) (n+1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      rw [Nat.add_sub_cancel, Nat.cast_sub hle]
      congr 1
      ring

private theorem correction_lattice_of_primitive {j : ℕ} {b c a h coeff peak I : ℝ}
    (_hb : 0 < b) (hc : 0 < c) (hh : 0 ≤ h) (hcoeff : 0 ≤ coeff) (n : ℕ)
    (hpk : ∀ x, coeff*sqrt b*positiveGaussianMoment (j+1) c x ≤ peak)
    (hI : ∀ u v, u ≤ v → (∫ x in u..v, positiveGaussianMoment (j+1) c x) ≤ I) :
    coeff*sqrt b * (h*(∑ i ∈ Finset.range (n+1), positiveGaussianMoment (j+1) c (a+(i:ℝ)*h))) ≤
      h*peak + coeff*sqrt b*I := by
  obtain ⟨hL,hR,_⟩ := positiveGaussianMoment_shape j hc
  obtain ⟨k,_,H⟩ := quasiConcave_lattice hh (positiveGaussianMoment_continuous _ _)
    (fun _ _ _ hxy hyz => between_le_of_unimodal hL hR hxy hyz) n
  have hi := hI a (a+(n:ℝ)*h) (by
    exact le_add_of_nonneg_right (by positivity))
  have hC : 0 ≤ coeff*sqrt b := by positivity
  calc
    _ ≤ coeff*sqrt b * (h*positiveGaussianMoment (j+1) c (a+(k:ℝ)*h) + I) :=
      mul_le_mul_of_nonneg_left (H.trans (add_le_add_right hi _)) hC
    _ = h*(coeff*sqrt b*positiveGaussianMoment (j+1) c (a+(k:ℝ)*h)) + coeff*sqrt b*I :=
      by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (hpk _) hh) _

/-- The sum of all three scaled local corrections on the signed standardized grid. -/
theorem normalCorrection_lattice {b a h : ℝ} {n : ℕ} (hb : 0 < b) (hh : 0 ≤ h) :
    sqrt b * (h * (∑ i ∈ Finset.range (n+1),
      (positiveGaussianMoment 1 (b/2) (-(a+(i:ℝ)*h)) +
      (1/12)*positiveGaussianMoment 1 (3*b/8) (a+(i:ℝ)*h) +
      (b/2)*positiveGaussianMoment 3 (3*b/8) (a+(i:ℝ)*h)))) ≤
      (26/9)/sqrt b + (13/6)*h := by
  have h1 := correction_lattice_of_primitive (j:=0) (a := -a-(n:ℝ)*h)
    (coeff:=1) (peak:=1) (I:=1/(2*(b/2))) hb (show 0 < b/2 by positivity)
    hh (by norm_num) n (by simpa using normalCorrection_peak_one hb)
    (fun u v huv => positiveMoment_one_integral_le (by positivity) huv)
  simp only [one_mul] at h1
  rw [← reflected_lattice_sum _ a h n] at h1
  have h2 := correction_lattice_of_primitive (j:=0) (a:=a)
    (coeff:=1/12) (peak:=1/6) (I:=1/(2*(3*b/8))) hb (show 0 < 3*b/8 by positivity)
    hh (by norm_num) n (normalCorrection_peak_linear hb)
    (fun u v huv => positiveMoment_one_integral_le (by positivity) huv)
  have h3 := correction_lattice_of_primitive (j:=2) (a:=a)
    (coeff:=b/2) (peak:=1) (I:=1/(2*(3*b/8)^2)) hb (show 0 < 3*b/8 by positivity)
    hh (by positivity) n (normalCorrection_peak_cubic hb)
    (fun u v huv => positiveMoment_three_integral_le (by positivity) huv)
  repeat rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsq := sq_sqrt hb.le
  have hs := sqrt_pos.mpr hb
  have he : sqrt b*(1/(2*(b/2))) +
       (1/12)*sqrt b*(1/(2*(3*b/8))) +
       (b/2)*sqrt b*(1/(2*(3*b/8)^2)) = (26/9)/sqrt b := by
    generalize sqrt b = S at hs hsq ⊢
    rw [← hsq]
    field_simp [hs.ne']
    <;> ring
  linarith only [h1,h2,h3,he]

#print axioms normalCorrection_lattice
#print axioms normalCorrection_peak_one
#print axioms normalCorrection_peak_linear
#print axioms normalCorrection_peak_cubic
#print axioms positiveGaussianMoment_shape
#print axioms positiveMoment_one_integral_le
#print axioms positiveMoment_three_integral_le
end AgrawalIV1
