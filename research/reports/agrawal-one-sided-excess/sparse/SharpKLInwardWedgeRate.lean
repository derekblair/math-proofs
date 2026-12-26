import SharpKLInwardSparseHigh
import Mathlib.Algebra.Order.Field.GeomSum

namespace SharpKL
open Real Set
open scoped BigOperators

theorem fitted_mass_le_one {n k : ℕ} (hn : 0<n) (hk : k≤n) :
    fittedMass n k≤1 := by
  let x : ℝ := (k:ℝ)/(n:ℝ)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hx : 0≤x := by dsimp [x]; positivity
  have hx₁ : x≤1 := (div_le_one hnR).2 (by exact_mod_cast hk)
  have hsum := add_pow x (1-x) n
  rw [show x+(1-x)=1 by ring,one_pow] at hsum
  rw [hsum]
  have hmem : k∈Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have hh := Finset.single_le_sum (s:=Finset.range (n+1))
    (f:=fun j => x^j*(1-x)^(n-j)*(n.choose j:ℝ))
    (fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg (sub_nonneg.mpr hx₁) _)) (Nat.cast_nonneg _))
    hmem
  apply le_trans _ hh
  have hsub : ((n-k:ℕ):ℝ)/(n:ℝ)=1-x := by
    unfold x
    rw [Nat.cast_sub hk]
    field_simp [hnR.ne']
  unfold fittedMass
  rw [hsub]
  change (n.choose k:ℝ)*x^k*(1-x)^(n-k)≤_
  exact le_of_eq (by ring)

private theorem exp_eleven_lt_61440 : exp (11:ℝ)<61440 := by
  rw [show (11:ℝ)=(11:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
  have h := pow_le_pow_left₀ (exp_pos (1:ℝ)).le
    (show exp 1≤(272/100:ℝ) by linarith only [Real.exp_one_lt_d9]) 11
  exact h.trans_lt (by norm_num)

private theorem exp_half_eleven_lt_288 : exp (11/2:ℝ)<288 := by
  by_contra! h
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤288) h 2
  rw [←exp_nat_mul,show (2:ℕ)*(11/2:ℝ)=11 by norm_num] at h₂
  have h₃ : (61440:ℝ)<(288:ℝ)^2 := by norm_num
  linarith only [h₂,h₃,exp_eleven_lt_61440]

/-- A two-interval split avoids differentiating q log(k/q) when bounding
the finite-binomial tail beyond k=768. -/
theorem inward_wedge_tail_score {n k : ℕ} (hn : 0<n) (hk : 768≤k) (hkn : k≤n)
    {p a : ℝ} (hp : 0<p) (hp' : p<1) (ha : 0≤a)
    (hq : (n:ℝ)*p∈Icc (1/192) (8/3)) (haq : (3/8)*((n:ℝ)*p)≤a) :
    (5/256:ℝ)*(k:ℝ)≤a*binScore n k p := by
  have hK : (768:ℝ)≤k := by exact_mod_cast hk
  have hP := inward_poisson_score_lower hn (by omega : 0<k) hkn hp hp'
  have hscaled := mul_le_mul_of_nonneg_left hP ha
  by_cases h : (n:ℝ)*p≤1/80
  · have hq' : (61440:ℝ)≤(k:ℝ)/((n:ℝ)*p) := by
      apply (le_div_iff₀ (by positivity)).2
      linarith only [h,hK]
    have hLog := Real.log_le_log (exp_pos (11:ℝ)) (exp_eleven_lt_61440.le.trans hq')
    rw [log_exp] at hLog
    have hA : (1/512:ℝ)≤a := by linarith only [haq,hq.1]
    have hRate : (5/256:ℝ)≤a*(log ((k:ℝ)/((n:ℝ)*p))-1) := by
      calc
        _ = (1/512:ℝ)*10 := by norm_num
        _ ≤ _ := mul_le_mul hA (by linarith only [hLog]) (by norm_num) ha
    nlinarith only [hscaled,mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg (α:=ℝ) k)]
  · have hq' : (288:ℝ)≤(k:ℝ)/((n:ℝ)*p) := by
      apply (le_div_iff₀ (by positivity)).2
      linarith only [hq.2,hK]
    have hLog := Real.log_le_log (exp_pos (11/2:ℝ)) (exp_half_eleven_lt_288.le.trans hq')
    rw [log_exp] at hLog
    have hA : (3/640:ℝ)≤a := by linarith only [haq,le_of_not_ge h]
    have hRate : (5/256:ℝ)≤a*(log ((k:ℝ)/((n:ℝ)*p))-1) := by
      calc
        _ ≤ (3/640:ℝ)*(9/2) := by norm_num
        _ ≤ _ := mul_le_mul hA (by linarith only [hLog]) (by norm_num) ha
    nlinarith only [hscaled,mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg (α:=ℝ) k)]

#print axioms inward_wedge_tail_score
#print axioms fitted_mass_le_one
end SharpKL
