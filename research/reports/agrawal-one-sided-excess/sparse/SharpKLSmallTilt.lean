import SharpKLLeaf
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace SharpKL
open Real
open scoped BigOperators

theorem small_tilt_of_mass_bound {n : Nat} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a)
    (hTilt : a ≤ 1/(16*(n:ℝ)))
    (hMass : (∑ k ∈ Finset.range (n+1), fittedMass n k) ≤ 4*sqrt (n:ℝ)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv,original_to_fitted hn hp hp']
  have haN : a*(n:ℝ)≤1/16 := by
    have hh := (le_div_iff₀ (show (0:ℝ) < 16*(n:ℝ) by positivity)).1 hTilt
    linarith only [hh]
  have hSq := Real.sqrt_le_sqrt haN
  have hquarter : sqrt (1/16:ℝ) = 1/4 := by
    have he : sqrt (16:ℝ)=4 := by rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq_eq_abs]; norm_num
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1),he]; norm_num
  rw [Real.sqrt_mul ha,hquarter] at hSq
  have ht : sqrt a*(4*sqrt (n:ℝ)) ≤ 1 := by linarith only [hSq]
  have hg (k:Nat) : gatedKernel n k p a ≤ exp (-1) := by
    unfold gatedKernel
    split
    · exact kernel_peak _
    · positivity
  have hsum : (∑ k ∈ Finset.range (n+1), fittedMass n k*gatedKernel n k p a) ≤
      (∑ k ∈ Finset.range (n+1), fittedMass n k)*exp (-1) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (hg k) (by unfold fittedMass; positivity)
  have hd : 0≤2*sqrt a := by positivity
  calc
    _ ≤ 2*sqrt a*((∑ k ∈ Finset.range (n+1), fittedMass n k)*exp (-1)) :=
      mul_le_mul_of_nonneg_left hsum hd
    _ ≤ 2*sqrt a*((4*sqrt (n:ℝ))*exp (-1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMass (exp_pos _).le) hd
    _ = (sqrt a*(4*sqrt (n:ℝ)))*(2*exp (-1)) := by ring
    _ ≤ 1*(2*exp (-1)) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 2/exp 1 := by rw [Real.exp_neg,div_eq_mul_inv,one_mul]

#print axioms small_tilt_of_mass_bound

def massSumUpper18 (n : Nat) : Nat :=
  ∑ k ∈ Finset.range (n+1), fittedUpper18 n k

theorem small_tilt_from_mass_integer {n : Nat} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a)
    (hTilt : a ≤ 1/(16*(n:ℝ)))
    (bound : (massSumUpper18 n)^2 ≤ 16*n*capScale18^2) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  apply small_tilt_of_mass_bound hn hp hp' ha hTilt
  have hS : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hs : (∑ k ∈ Finset.range (n+1), fittedMass n k)
      ≤ (massSumUpper18 n:ℝ)/(capScale18:ℝ) := by
    unfold massSumUpper18
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    exact fittedUpper18_sound hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  apply hs.trans
  apply (div_le_iff₀ hS).2
  have hR : (massSumUpper18 n:ℝ)^2 ≤ (16:ℝ)*(n:ℝ)*(capScale18:ℝ)^2 := by exact_mod_cast bound
  have hEq : (4*sqrt (n:ℝ)*(capScale18:ℝ))^2=(16:ℝ)*(n:ℝ)*(capScale18:ℝ)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [←hEq] at hR
  by_contra h
  have lt : (4*sqrt (n:ℝ)*(capScale18:ℝ)) < (massSumUpper18 n:ℝ) := lt_of_not_ge h
  have hc : (4*sqrt (n:ℝ)*(capScale18:ℝ))^2 < (massSumUpper18 n:ℝ)^2 := by
    simpa only [pow_two] using mul_self_lt_mul_self (by positivity) lt
  exact (not_lt_of_ge hR) hc

set_option maxRecDepth 100000 in
theorem small_tilt_mass_1_to_32 {n : Nat} (hn : 1≤n) (hn32 : n≤32) :
    (massSumUpper18 n)^2 ≤ 16*n*capScale18^2 := by
  interval_cases n <;> decide +kernel

theorem small_tilt_1_to_32 {n : Nat} (hn : 1≤n) (hn32 : n≤32) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a)
    (hTilt : a ≤ 1/(16*(n:ℝ))) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 :=
  small_tilt_from_mass_integer hn hp hp' ha hTilt (small_tilt_mass_1_to_32 hn hn32)

#print axioms small_tilt_from_mass_integer
#print axioms small_tilt_1_to_32

end SharpKL
