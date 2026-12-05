import SharpKLLeaf

namespace SharpKL
open Real

/-- Dropping the positive intensity term gives a uniform linear lower bound in
the positive count, including the all-success endpoint. -/
theorem tiny_intensity_score {n k : ℕ} (hn : 0<n) (hk : 0<k) (hkn : k≤n)
    {p : ℝ} (hp : 0<p) (hp' : p<1) :
    (k:ℝ)*(-log ((n:ℝ)*p)-1) ≤ binScore n k p := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hknR : (k:ℝ)≤n := by exact_mod_cast hkn
  let l := n-k
  have hs : (l:ℝ)=(n:ℝ)-(k:ℝ) := Nat.cast_sub hkn
  have hOne : 0<1-p := sub_pos.mpr hp'
  have hLogK : 0≤log (k:ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hFirst : -log ((n:ℝ)*p) ≤ log ((k:ℝ)/(n:ℝ)) - log p := by
    rw [Real.log_mul hnR.ne' hp.ne', Real.log_div hkR.ne' hnR.ne']
    linarith only [hLogK]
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
  have hf := mul_le_mul_of_nonneg_left hFirst hkR.le
  have hnP : 0≤(n:ℝ)*p := by positivity
  unfold binScore scoreFun
  change (k:ℝ)*(-log ((n:ℝ)*p)-1) ≤ (k:ℝ)*log ((k:ℝ)/(n:ℝ)) +
    (l:ℝ)*log ((l:ℝ)/(n:ℝ)) - (k:ℝ)*log p - (l:ℝ)*log (1-p)
  linear_combination hf + hSecond + hnP

theorem tiny_intensity_score_33 {n k : ℕ} (hn : 0<n) (hk : 0<k) (hkn : k≤n)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (hq : (n:ℝ)*p≤exp (-34)) :
    33*(k:ℝ) ≤ binScore n k p := by
  have h := Real.log_le_log (show 0<(n:ℝ)*p by positivity) hq
  rw [Real.log_exp] at h
  calc
    _ ≤ (k:ℝ)*(-log ((n:ℝ)*p)-1) := by
      rw [mul_comm (33:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [h]) (Nat.cast_nonneg _)
    _ ≤ _ := tiny_intensity_score hn hk hkn hp hp'

/-- Elementary exponential majorant, with the factor 2 coming from rescaling
the same kernel at half the argument. -/
theorem kernel_le_exp_half (z : ℝ) :
    kernel z ≤ (2*exp (-1))*exp (-z/2) := by
  have h := mul_le_mul_of_nonneg_right (kernel_peak (z/2)) (show 0≤2*exp (-z/2) by positivity)
  unfold kernel at h ⊢
  rw [show -z = -(z/2)+(-z/2) by ring, Real.exp_add]
  ring_nf at h ⊢
  exact h

#print axioms tiny_intensity_score_33
#print axioms kernel_le_exp_half
end SharpKL
