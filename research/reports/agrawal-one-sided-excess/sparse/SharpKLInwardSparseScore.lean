import SharpKLTinyInward
import SharpKLInwardMidpointFar

namespace SharpKL
open Real Set
open scoped BigOperators

theorem inward_poisson_score_lower {n k : ℕ} (hn : 0<n) (hk : 0<k) (hkn : k≤n)
    {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (k:ℝ)*(log ((k:ℝ)/((n:ℝ)*p))-1) ≤ binScore n k p := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hknR : (k:ℝ)≤n := by exact_mod_cast hkn
  let l := n-k
  have hs : (l:ℝ)=(n:ℝ)-(k:ℝ) := Nat.cast_sub hkn
  have hOne : 0<1-p := sub_pos.mpr hp'
  have hFirst : log ((k:ℝ)/((n:ℝ)*p)) = log ((k:ℝ)/(n:ℝ)) - log p := by
    rw [Real.log_div hkR.ne' (by positivity : (n:ℝ)*p≠0),
      Real.log_mul hnR.ne' hp.ne',Real.log_div hkR.ne' hnR.ne']
    ring
  have hSecond : (n:ℝ)*p - (k:ℝ) ≤ (l:ℝ)*(log ((l:ℝ)/(n:ℝ))-log (1-p)) := by
    by_cases hz : l=0
    · have he : k=n := by dsimp [l] at hz; omega
      rw [hz, Nat.cast_zero,zero_mul,he]
      nlinarith only [hnR,hp',mul_nonneg hnR.le hOne.le]
    · have hl : (0:ℝ)<l := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hratio : 0<(n:ℝ)*(1-p)/(l:ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (by positivity : (n:ℝ)*(1-p)≠0) hl.ne',
        Real.log_mul hnR.ne' hOne.ne'] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog hl.le
      have he : (l:ℝ)*((n:ℝ)*(1-p)/(l:ℝ)-1)=(n:ℝ)*(1-p)-(l:ℝ) := by
        field_simp [hl.ne']
      rw [he] at hm
      rw [Real.log_div hl.ne' hnR.ne']
      linear_combination hm - hs
  have hf := congrArg (fun x : ℝ => (k:ℝ)*x) hFirst
  have hnP : 0≤(n:ℝ)*p := by positivity
  unfold binScore scoreFun
  change (k:ℝ)*(log ((k:ℝ)/((n:ℝ)*p))-1) ≤ (k:ℝ)*log ((k:ℝ)/(n:ℝ)) +
    (l:ℝ)*log ((l:ℝ)/(n:ℝ)) - (k:ℝ)*log p - (l:ℝ)*log (1-p)
  linear_combination hf + hSecond + hnP


theorem exp_21_4_lt_192 : exp (21/4:ℝ)<192 := by
  have he : exp 1 < (272/100:ℝ) := by linarith only [Real.exp_one_lt_d9]
  have hP : (exp 1)^21 ≤ (272/100:ℝ)^21 :=
    pow_le_pow_left₀ (exp_pos _).le he.le _
  have hEq : (exp (21/4:ℝ))^4 = (exp 1)^21 := by
    rw [←exp_nat_mul,←exp_nat_mul]
    congr 1
    norm_num
  by_contra! h
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤192) h 4
  rw [hEq] at hb
  have hc := hb.trans hP
  norm_num at hc

theorem inward_small_intensity_score_prefix {n k : ℕ} (hn : 0<n) (hk : 0<k) (hkn : k≤n)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (hq : (n:ℝ)*p≤1/192) :
    (17/4:ℝ)*(k:ℝ) ≤ binScore n k p := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hK : (1:ℝ)≤k := by exact_mod_cast hk
  have hrat : (192:ℝ)≤(k:ℝ)/((n:ℝ)*p) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [hq,hK]
  have hL := Real.log_le_log (exp_pos (21/4:ℝ)) (exp_21_4_lt_192.le.trans hrat)
  rw [Real.log_exp] at hL
  exact (by nlinarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) k)] :
      (17/4:ℝ)*(k:ℝ)≤k*(log ((k:ℝ)/((n:ℝ)*p))-1)).trans
    (inward_poisson_score_lower hn hk hkn hp hp')

theorem inward_small_intensity_score_far {n k : ℕ} (hn : 0<n) (hk : 0<k) (hkn : k≤n)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (hq : (n:ℝ)*p≤1/192) (hN : 1024≤n) (hcut : n<32*k) :
    (6:ℝ)*(k:ℝ) ≤ binScore n k p := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hK : (n:ℝ)<32*(k:ℝ) := by exact_mod_cast hcut
  have hrat : (6144:ℝ)≤(k:ℝ)/((n:ℝ)*p) := by
    apply (le_div_iff₀ (by positivity)).2
    have hK' : (32:ℝ)≤k := by exact_mod_cast (show 32≤k by omega)
    linarith only [hq,hK']
  have hE : exp (7:ℝ)<6144 := by
    rw [show (7:ℝ)=(7:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    have hh := pow_le_pow_left₀ (exp_pos (1:ℝ)).le
      (show exp 1≤(3:ℝ) by linarith only [Real.exp_one_lt_d9]) 7
    exact hh.trans_lt (by norm_num)
  have hL := Real.log_le_log (exp_pos (7:ℝ)) (hE.le.trans hrat)
  rw [Real.log_exp] at hL
  exact (by nlinarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) k)] :
      (6:ℝ)*(k:ℝ)≤k*(log ((k:ℝ)/((n:ℝ)*p))-1)).trans
    (inward_poisson_score_lower hn hk hkn hp hp')

#print axioms inward_small_intensity_score_prefix
#print axioms inward_small_intensity_score_far
end SharpKL
