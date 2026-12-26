import SharpKLInwardMovingWeights
import SharpKLInwardLattice

namespace SharpKL
open Real Set

noncomputable def movingLowLeft (p u : ℝ) : ℝ := sqrt (2*p+(1-p)*u^2)
noncomputable def movingLowRight (p u : ℝ) : ℝ := sqrt ((1-p)*(2-u^2))
noncomputable def movingHighRight (p u : ℝ) : ℝ := sqrt (1-p)*u

theorem movingLowLeft_deriv {p u : ℝ} (hp : 0<p) (hp' : p≤1) :
    HasDerivAt (movingLowLeft p) ((1-p)*u/movingLowLeft p u) u := by
  have h : 0<2*p+(1-p)*u^2 :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg _))
  have hD := ((hasDerivAt_id u).pow 2).const_mul (1-p)
  have hD' := hD.const_add (2*p)
  convert hD'.sqrt h.ne' using 1
  · rfl
  · simp only [movingLowLeft, Pi.pow_apply, id_eq, Nat.reduceSubDiff, pow_one, Nat.cast_ofNat, mul_one]
    ring

theorem movingLowRight_deriv {p u : ℝ} (hp : p<1) (hu : u∈Icc (0:ℝ) 1) :
    HasDerivAt (movingLowRight p) (-(1-p)*u/movingLowRight p u) u := by
  have hu2 : u^2≤1 := by simpa using pow_le_pow_left₀ hu.1 hu.2 2
  have h : 0<(1-p)*(2-u^2) := mul_pos (sub_pos.mpr hp) (by linarith only [hu2])
  have hD := ((hasDerivAt_id u).pow 2).const_sub 2
  have hD' := hD.const_mul (1-p)
  convert hD'.sqrt h.ne' using 1
  · rfl
  · simp only [movingLowRight, Pi.pow_apply, id_eq, Nat.reduceSubDiff, pow_one, Nat.cast_ofNat, mul_one]
    ring

theorem movingHighRight_deriv (p u : ℝ) :
    HasDerivAt (movingHighRight p) (sqrt (1-p)) u := by
  change HasDerivAt (fun t : ℝ => sqrt (1-p)*t) (sqrt (1-p)) u
  simpa using (hasDerivAt_id u).const_mul (sqrt (1-p))

private theorem eq_of_nonneg_squares {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (h : x^2=y^2) : x=y := by
  have hh : (x-y)*(x+y)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hh with he|he <;> linarith only [hx,hy,he]

private theorem weight_sq_nonneg {p u : ℝ} (hp : 0<p) (hp' : p≤1)
    (hu : u∈Icc (0:ℝ) 1) : 0 ≤ inwardLowerWeightSq p u := by
  have hu2 : u^2≤1 := by simpa using pow_le_pow_left₀ hu.1 hu.2 2
  have hv : 0≤(1-p)*u^2 := mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg _)
  unfold inwardLowerWeightSq
  exact div_nonneg (div_nonneg hv (by linarith only [hp,hv])) (by linarith only [hu2])

theorem movingLowLeft_jac {p u : ℝ} (hp : 0<p) (hp' : p<1)
    (hu : u∈Icc (0:ℝ) 1) :
    jacWeight (1/2) (movingLowLeft p u ^ 2) * ((1-p)*u/movingLowLeft p u) =
      inwardLowerWeight p u := by
  have hu2 : u^2≤1 := by simpa using pow_le_pow_left₀ hu.1 hu.2 2
  have hp0 := sub_pos.mpr hp'
  have hv := mul_nonneg hp0.le (sq_nonneg u)
  have hl : 0<2*p+(1-p)*u^2 := by linarith only [hp,hv]
  have hr : 0<1-(2*p+(1-p)*u^2)/2 := by
    have h := mul_pos hp0 (show 0<1-u^2/2 by linarith only [hu2])
    nlinarith only [h]
  apply eq_of_nonneg_squares
  · unfold jacWeight movingLowLeft
    exact mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _))
      (div_nonneg (mul_nonneg hp0.le hu.1) (sqrt_nonneg _))
  · unfold inwardLowerWeight
    positivity
  unfold jacWeight movingLowLeft inwardLowerWeight
  rw [Real.sq_sqrt hl.le, Real.sq_sqrt (weight_sq_nonneg hp hp'.le hu)]
  rw [show (1:ℝ)/2*(2*p+(1-p)*u^2)=(2*p+(1-p)*u^2)/2 by ring,
    mul_pow, inv_pow, div_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hl.le]
  unfold inwardLowerWeightSq
  have hw : 0<1-u^2/2 := by linarith only [hu2]
  suffices he :
      ((1-p)*u)^2/((1-(2*p+(1-p)*u^2)/2)*(2*p+(1-p)*u^2)) =
      ((1-p)*u^2)/((2*p+(1-p)*u^2)*(1-u^2/2)) by
    simpa only [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm] using he
  apply (div_eq_div_iff (mul_ne_zero hr.ne' hl.ne') (mul_ne_zero hl.ne' hw.ne')).2
  ring

theorem movingLowRight_jac {p u : ℝ} (hp : 0<p) (hp' : p<1)
    (hu : u∈Icc (0:ℝ) 1) :
    jacWeight (1/2) (movingLowRight p u ^ 2) * ((1-p)*u/movingLowRight p u) =
      inwardLowerWeight p u := by
  have hu2 : u^2≤1 := by simpa using pow_le_pow_left₀ hu.1 hu.2 2
  have hp0 := sub_pos.mpr hp'
  have hv := mul_nonneg hp0.le (sq_nonneg u)
  have hl : 0<(1-p)*(2-u^2) := mul_pos hp0 (by linarith only [hu2])
  have hr : 0<1-(1-p)*(2-u^2)/2 := by nlinarith only [hp,hv]
  apply eq_of_nonneg_squares
  · unfold jacWeight movingLowRight
    exact mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _))
      (div_nonneg (mul_nonneg hp0.le hu.1) (sqrt_nonneg _))
  · unfold inwardLowerWeight
    positivity
  unfold jacWeight movingLowRight inwardLowerWeight
  rw [Real.sq_sqrt hl.le, Real.sq_sqrt (weight_sq_nonneg hp hp'.le hu)]
  rw [show (1:ℝ)/2*((1-p)*(2-u^2))=(1-p)*(2-u^2)/2 by ring,
    mul_pow, inv_pow, div_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hl.le]
  unfold inwardLowerWeightSq
  have hh : 2*p+(1-p)*u^2≠0 := by linarith only [hp,hv]
  have hw : 0<1-u^2/2 := by linarith only [hu2]
  suffices he :
      ((1-p)*u)^2/((1-(1-p)*(2-u^2)/2)*((1-p)*(2-u^2))) =
      ((1-p)*u^2)/((2*p+(1-p)*u^2)*(1-u^2/2)) by
    simpa only [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm] using he
  apply (div_eq_div_iff (mul_ne_zero hr.ne' hl.ne') (mul_ne_zero hh hw.ne')).2
  ring

theorem movingHighRight_jac {p u : ℝ} (hp : 0≤p) (hp' : p≤1)
    (hu : u∈Icc (0:ℝ) 1) :
    jacWeight (1/2) (movingHighRight p u ^ 2)*sqrt (1-p)=inwardUpperWeight p u := by
  have hu2 : u^2≤1 := by simpa using pow_le_pow_left₀ hu.1 hu.2 2
  have hp0 := sub_nonneg.mpr hp'
  have hr' := mul_le_mul_of_nonneg_left hu2 hp0
  have hr : 0<1-(1-p)*u^2/2 := by linarith only [hp,hr']
  apply eq_of_nonneg_squares
  · unfold jacWeight
    positivity
  · unfold inwardUpperWeight
    positivity
  unfold jacWeight movingHighRight inwardUpperWeight inwardUpperWeightSq
  rw [mul_pow (sqrt (1-p)), Real.sq_sqrt hp0, mul_pow, inv_pow, Real.sq_sqrt hp0]
  rw [show (1:ℝ)/2*((1-p)*u^2)=(1-p)*u^2/2 by ring, Real.sq_sqrt hr.le,
    Real.sq_sqrt (div_nonneg hp0 hr.le)]
  rw [div_eq_mul_inv]; ring

#print axioms movingLowLeft_deriv
#print axioms movingLowRight_deriv
#print axioms movingHighRight_deriv
#print axioms movingLowLeft_jac
#print axioms movingLowRight_jac
#print axioms movingHighRight_jac
end SharpKL
