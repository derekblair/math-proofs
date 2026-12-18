import Mathlib

namespace BinomialAngularKL
open Real Set

/-- Arithmetic bridge for the one-sided comparator; the exponential premise
follows from the independent rational enclosure at the cutoff. -/
theorem one_sided_small_comparator {T x : ℝ}
    (hExp : exp (T/40) ≤ 104381/100000)
    (hx0 : 0 ≤ x) (hx : x ≤ 1/40) :
    41/50 + (9/50)*exp (x*T)/(1-x) ≤ 1/√(1-x) := by
  let t : ℝ := 40*x
  let r : ℝ := 98742/100000
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hv := convexOn_exp.2 (show (0:ℝ)∈univ by trivial)
    (show T/40∈univ by trivial) (sub_nonneg.mpr ht1) ht0 (show 1-t+t=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at hv
  have hu : exp (x*T) ≤ (1-t)+t*(104381/100000) := by
    rw [show x*T=t*(T/40) by dsimp [t]; ring]
    exact hv.trans (add_le_add_right (mul_le_mul_of_nonneg_left hExp ht0) _)
  have hrr : r^2 ≤ (1:ℝ)-1/40 := by dsimp [r]; norm_num
  have hsq : ((1-t)+t*r)^2 ≤ 1-x := by
    have h₀ := mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg (1-r))
    have h₁ := mul_le_mul_of_nonneg_left hrr ht0
    calc
      _ = (1-t)+t*r^2-t*(1-t)*(1-r)^2 := by ring
      _ ≤ (1-t)+t*(1-1/40) := (sub_le_self _ h₀).trans (add_le_add_right h₁ _)
      _ = _ := by dsimp [t]; ring
  have hroot : (1-t)+t*r ≤ √(1-x) := by
    apply le_trans _ (sqrt_le_sqrt hsq)
    rw [sqrt_sq_eq_abs]
    exact le_abs_self _
  have hden : 0 < 1-x := by linarith
  have hs : 0 < √(1-x) := sqrt_pos.2 hden
  have he : (1:ℝ)/√(1-x) = √(1-x)/(1-x) := by
    apply (div_eq_div_iff hs.ne' hden.ne').2
    simpa [pow_two] using (sq_sqrt hden.le).symm
  rw [he]
  apply (le_div_iff₀ hden).2
  calc
    _ = (41/50)*(1-x)+(9/50)*exp (x*T) := by field_simp
    _ ≤ (41/50)*(1-x)+(9/50)*((1-t)+t*(104381/100000)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 9/50)) _
    _ ≤ (1-t)+t*r := by
      dsimp [r,t]
      norm_num
      linarith
    _ ≤ _ := hroot

#print axioms one_sided_small_comparator
end BinomialAngularKL
