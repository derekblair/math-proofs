
open Real BigOperators

namespace AgrawalIV1

theorem real_exp_hasSum (t : ℝ) :
    HasSum (fun j : ℕ => t^j/(j.factorial:ℝ)) (exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) t)

private theorem exp_tail₂ (t : ℝ) :
    (∑' j : ℕ, t^(j+2)/((j+2).factorial:ℝ)) = exp t-1-t := by
  have h := (real_exp_hasSum t).summable.sum_add_tsum_nat_add 2
  have he : (∑ j ∈ Finset.range 2, t^j/(j.factorial:ℝ)) = 1+t := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [(real_exp_hasSum t).tsum_eq,he] at h
  linarith

/-- A positive second-order exponential remainder scales at most quadratically. -/
theorem exp_remainder_scale {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) :
    exp (r*t)-1-r*t ≤ r^2*(exp t-1-t) := by
  let f : ℕ → ℝ := fun j => (r*t)^(j+2)/((j+2).factorial:ℝ)
  let g : ℕ → ℝ := fun j => t^(j+2)/((j+2).factorial:ℝ)
  have hf : Summable f := (summable_nat_add_iff 2).2 (real_exp_hasSum (r*t)).summable
  have hg : Summable g := (summable_nat_add_iff 2).2 (real_exp_hasSum t).summable
  have hpoint (j : ℕ) : f j ≤ r^2*g j := by
    have hp : r^(j+2) ≤ r^2 := pow_le_pow_of_le_one hr hr' (by omega)
    unfold f g
    rw [mul_pow]
    calc
      _ ≤ (r^2*t^(j+2))/((j+2).factorial:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
      _ = _ := by ring
  have H := Summable.tsum_le_tsum hpoint hf (hg.mul_left (r^2))
  rw [tsum_mul_left] at H
  simpa only [f,g,exp_tail₂] using H

private theorem small_tilt_target {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/8) :
    1+(87/100:ℝ)*x+(139/75:ℝ)*x^2 ≤ 2/sqrt (1-x)-1 := by
  let p := 1+x/2+3*x^2/8+5*x^3/16
  have h1 : 0 < 1-x := by linarith
  have hs : 0 < sqrt (1-x) := sqrt_pos.2 h1
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hsq : p^2*(1-x) ≤ 1 := by
    have he : p^2*(1-x) =
        1-(35*x^4/64+7*x^5/32+35*x^6/256+25*x^7/256) := by dsimp [p]; ring
    rw [he]
    exact sub_le_self _ (by positivity)
  have hpS : p*sqrt (1-x) ≤ 1 := by
    have h := show (p*sqrt (1-x))^2 ≤ 1 by rwa [mul_pow,sq_sqrt h1.le]
    nlinarith only [h, mul_nonneg hp hs.le]
  have htarget : 2*p-1 ≤ 2/sqrt (1-x)-1 := by
    apply sub_le_sub_right _ 1
    apply (le_div_iff₀ hs).2
    linarith only [hpS,show (2*p)*sqrt (1-x)=2*(p*sqrt (1-x)) by ring]
  have hQ : 0 ≤ 13/100-(139/75-3/4)*x+5*x^2/8 := by
    have hz : 0 ≤ (1/8-x)*((139/75-3/4)-(5/8)*(x+1/8)) :=
      mul_nonneg (sub_nonneg.mpr hx') (by linarith)
    nlinarith only [hz]
  apply le_trans _ htarget
  dsimp [p]
  nlinarith only [mul_nonneg hx hQ]

/-- Small-tilt IV.1 from just the mean bound and one anchor MGF bound.
Works for every finite probability mass function. -/
theorem small_tilt_of_mean_anchor {ι : Type*} (S : Finset ι) {w Y : ι → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/8)
    (hw : ∀ k ∈ S, 0 ≤ w k) (hY : ∀ k ∈ S, 0 ≤ Y k)
    (hmass : ∑ k ∈ S, w k = 1)
    (hmean : ∑ k ∈ S, w k*Y k ≤ 87/100)
    (hanchor : ∑ k ∈ S, w k*exp (Y k/4) ≤ 4/3) :
    (∑ k ∈ S, w k*exp (x*Y k)) ≤ 2/sqrt (1-x)-1 := by
  have hcoef : 0 ≤ x-4*x^2 := by
    nlinarith only [mul_nonneg hx (show 0 ≤ 1-4*x by linarith)]
  have hpt (k : ι) (hk : k ∈ S) :
      w k*exp (x*Y k) ≤
        w k + (x-4*x^2)*(w k*Y k) + (16*x^2)*(w k*exp (Y k/4)-w k) := by
    have h := exp_remainder_scale (r:=4*x) (t:=Y k/4)
      (by positivity) (by linarith) (by exact div_nonneg (hY k hk) (by norm_num))
    rw [show 4*x*(Y k/4)=x*Y k by ring] at h
    have h0 : exp (x*Y k) ≤ 1+(x-4*x^2)*Y k + (16*x^2)*(exp (Y k/4)-1) := by
      nlinarith only [h]
    have h1 := mul_le_mul_of_nonneg_left h0 (hw k hk)
    convert h1 using 1
    ring
  have H := Finset.sum_le_sum hpt
  repeat rw [Finset.sum_add_distrib] at H
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hmass] at H
  have hm := mul_le_mul_of_nonneg_left hmean hcoef
  have ha := mul_le_mul_of_nonneg_left (sub_le_sub_right hanchor 1)
    (show 0 ≤ 16*x^2 by positivity)
  have h : (∑ k ∈ S, w k*exp (x*Y k)) ≤ 1+(87/100:ℝ)*x+(139/75:ℝ)*x^2 := by
    nlinarith only [H,hm,ha]
  exact h.trans (small_tilt_target hx hx')

#print axioms exp_remainder_scale
#print axioms small_tilt_of_mean_anchor

end AgrawalIV1
