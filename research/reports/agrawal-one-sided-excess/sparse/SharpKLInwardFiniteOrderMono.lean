import SharpKLOutwardMassMonotone
import SharpKLInwardWedgeBracket
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace SharpKL
open Real Set
set_option maxRecDepth 15000

theorem binScore_intensity_form {n k : ℕ} (hn : 0<n) (hk : 0<k) (hkn : k≤n)
    {p : ℝ} (hp : 0<p) (hp' : p<1) :
    let q := (n:ℝ)*p
    let l := ((n-k:ℕ):ℝ)
    binScore n k p = (k:ℝ)*log ((k:ℝ)/q)+l*log (l/((n:ℝ)-q)) := by
  let q := (n:ℝ)*p
  let l := ((n-k:ℕ):ℝ)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hq : 0<q := by dsimp [q]; positivity
  have hqN : q<(n:ℝ) := by
    dsimp [q]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hp' hnR
  have hL : log ((k:ℝ)/q)=log ((k:ℝ)/(n:ℝ))-log p := by
    rw [log_div hkR.ne' hq.ne',log_div hkR.ne' hnR.ne']
    dsimp [q]
    rw [log_mul hnR.ne' hp.ne']
    ring
  have hZ : (n:ℝ)-q=(n:ℝ)*(1-p) := by dsimp [q]; ring
  unfold binScore scoreFun
  change (k:ℝ)*log ((k:ℝ)/(n:ℝ))+l*log (l/(n:ℝ))-(k:ℝ)*log p-l*log (1-p) =
    (k:ℝ)*log ((k:ℝ)/q)+l*log (l/((n:ℝ)-q))
  rw [hL]
  by_cases h : l=0
  · simp only [h,zero_mul,add_zero,sub_zero]
    ring
  have hLN : 0<l := lt_of_le_of_ne (by dsimp [l]; positivity) (Ne.symm h)
  rw [log_div hLN.ne' (sub_pos.mpr hqN).ne',hZ,
      log_mul hnR.ne' (sub_pos.mpr hp').ne',log_div hLN.ne' hnR.ne']
  ring

theorem log_growth_scaled_mono {x y c : ℝ} (hx : 0<x) (hxy : x≤y) (hc : 0≤c) :
    x*log (1+c/x)≤y*log (1+c/y) := by
  have hy := hx.trans_le hxy
  have hα : x/y∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hy).2 hxy⟩
  have hU : 0<1+c/x := by positivity
  have jump : (x/y)*(1+c/x)+(1-x/y)*(1:ℝ)=1+c/y := by
    field_simp [hx.ne',hy.ne']
    <;> ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hU) (mem_Ioi.mpr (by norm_num : (0:ℝ)<1))
    hα.1 (sub_nonneg.mpr hα.2) (by ring : x/y+(1-x/y)=1)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero] at h
  rw [jump] at h
  have h' := mul_le_mul_of_nonneg_right h hy.le
  have ex : (x/y)*log (1+c/x)*y = x*log (1+c/x) := by field_simp [hy.ne']
  rwa [ex,mul_comm (log (1+c/y)) y] at h'

theorem signed_binScore_antitone_order {m n k : ℕ} (hk : 0<k) (hkm : k≤m) (hmn : m≤n)
    {q : ℝ} (hq : 0<q) (hqk : q≤k) (hqm : q<(m:ℝ)) :
    binScore n k (q/(n:ℝ))≤binScore m k (q/(m:ℝ)) := by
  have hm₀ : 0<m := hk.trans_le hkm
  have hn₀ : 0<n := hm₀.trans_le hmn
  have hkn : k≤n := hkm.trans hmn
  have hm : (0:ℝ)<m := by exact_mod_cast hm₀
  have hn : (0:ℝ)<n := by exact_mod_cast hn₀
  have hmnR : (m:ℝ)≤n := by exact_mod_cast hmn
  have hqn := hqm.trans_le hmnR
  let c := (k:ℝ)-q
  let x := (m:ℝ)-(k:ℝ)
  let y := (n:ℝ)-(k:ℝ)
  have hc : 0≤c := sub_nonneg.mpr hqk
  have hx : 0≤x := sub_nonneg.mpr (by exact_mod_cast hkm)
  have hxy : x≤y := sub_le_sub_right hmnR _
  have hy := hx.trans hxy
  have hcX : (m:ℝ)-q=x+c := by dsimp [x,c]; ring
  have hcY : (n:ℝ)-q=y+c := by dsimp [y,c]; ring
  have hqM : (m:ℝ)*(q/(m:ℝ))=q := by field_simp [hm.ne']
  have hqN : (n:ℝ)*(q/(n:ℝ))=q := by field_simp [hn.ne']
  rw [binScore_intensity_form hn₀ hk hkn (div_pos hq hn) ((div_lt_one hn).2 hqn),
    binScore_intensity_form hm₀ hk hkm (div_pos hq hm) ((div_lt_one hm).2 hqm)]
  rw [hqM,hqN,Nat.cast_sub hkm,Nat.cast_sub hkn,hcX,hcY]
  change (k:ℝ)*log ((k:ℝ)/q)+y*log (y/(y+c))≤
    (k:ℝ)*log ((k:ℝ)/q)+x*log (x/(x+c))
  apply add_le_add le_rfl
  rcases hx.eq_or_lt with he|hX
  · rw [←he,zero_mul]
    have hRat : y/(y+c)≤1 := (div_le_one (by rw [←hcY]; linarith only [hqn])).2 (by linarith only [hc])
    exact mul_nonpos_of_nonneg_of_nonpos hy (log_nonpos (by positivity) hRat)
  · have hY := hX.trans_le hxy
    have hEq (z : ℝ) (hz : 0<z) : log (z/(z+c))=-log (1+c/z) := by
      have hr : 1+c/z=(z+c)/z := by field_simp [hz.ne']
      rw [hr,←log_inv,inv_div]
    rw [hEq _ hX,hEq _ hY]
    linarith only [log_growth_scaled_mono hX hxy hc]

#print axioms signed_binScore_antitone_order
end SharpKL
