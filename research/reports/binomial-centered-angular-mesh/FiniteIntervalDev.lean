
namespace AgrawalIV1
open Real
open scoped BigOperators

private theorem countKL_count_left {N k j q : ℝ}
    (hk : 0≤k) (hkj : k≤j) (hjq : j≤q) (hq : 0<q) (hqN : q<N) :
    countKL N j q ≤ countKL N k q := by
  unfold countKL
  exact add_le_add (poissonDev_count_left hk hkj hjq hq)
    (poissonDev_count_right (sub_pos.mpr hqN) (by linarith) (by linarith))

private theorem countKL_count_right {N k j q : ℝ}
    (hq : 0<q) (hqj : q≤j) (hjk : j≤k) (hkN : k≤N) (hqN : q<N) :
    countKL N j q ≤ countKL N k q := by
  unfold countKL
  exact add_le_add (poissonDev_count_right hq hqj hjk)
    (poissonDev_count_left (sub_nonneg.mpr hkN) (by linarith) (by linarith) (sub_pos.mpr hqN))

def finiteIntDevAt (N k z : ℕ) : ℕ :=
  poissonQuickIntDev k z + poissonQuickIntDev (N-k) (1024*N-z)

theorem finiteIntDevAt_sound (N k z : ℕ) (hk : k≤N) (hz : 0<z) (hN : z<1024*N) :
    (finiteIntDevAt N k z:ℝ) ≤ (2:ℝ)^40*countKL (N:ℝ) k ((z:ℝ)/1024) := by
  have hcomp : 0<1024*N-z := by omega
  have hc : ((1024*N-z:ℕ):ℝ)/1024=(N:ℝ)-(z:ℝ)/1024 := by
    rw [Nat.cast_sub hN.le]
    push_cast
    ring
  unfold finiteIntDevAt countKL
  rw [Nat.cast_add, mul_add]
  apply add_le_add (poissonQuickIntDev_sound k z hz)
  simpa only [hc,Nat.cast_sub hk] using poissonQuickIntDev_sound (N-k) (1024*N-z) hcomp

def finiteIntervalDev (N l u i v : ℕ) : ℕ :=
  if 1024*(v-1)<l then finiteIntDevAt N (v-1) l else
  if u<1024*i then finiteIntDevAt N i u else 0

theorem finiteIntervalDev_sound {N l u i v k : ℕ} (hlu : l≤u) (hu : 0<u) (huN : u<1024*N)
    (hi : i≤k) (hk : k<v) (hv : v≤N+1) :
    (finiteIntervalDev N l u i v:ℝ) ≤ (2:ℝ)^40*countKL (N:ℝ) k (poissonIntervalFit l u k) := by
  have hluR : (l:ℝ)/1024≤(u:ℝ)/1024 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlu) (by norm_num)
  have huR : 0<(u:ℝ)/1024 := div_pos (by exact_mod_cast hu) (by norm_num)
  have huNR : (u:ℝ)/1024<(N:ℝ) := (div_lt_iff₀ (by norm_num)).2 (by exact_mod_cast (show u<N*1024 by omega))
  have hkN : (k:ℝ)≤N := by exact_mod_cast (show k≤N by omega)
  unfold finiteIntervalDev
  split_ifs with hL hU
  · have hL' : (1024:ℝ)*((v-1:ℕ):ℝ)<l := by exact_mod_cast hL
    have hV : ((v-1:ℕ):ℝ)≤(l:ℝ)/1024 := (le_div_iff₀ (by norm_num)).2 (by linarith)
    have hK : (k:ℝ)≤((v-1:ℕ):ℝ) := by exact_mod_cast (show k≤v-1 by omega)
    have hl : 0<l := by omega
    have hlR : 0<(l:ℝ)/1024 := div_pos (by exact_mod_cast hl) (by norm_num)
    unfold poissonIntervalFit
    rw [min_eq_left ((hK.trans hV).trans hluR),max_eq_left (hK.trans hV)]
    exact (finiteIntDevAt_sound N (v-1) l (by omega) hl (hlu.trans_lt huN)).trans
      (mul_le_mul_of_nonneg_left (countKL_count_left (by positivity) hK hV hlR (hluR.trans_lt huNR)) (by positivity))
  · have hU' : (u:ℝ)<1024*(i:ℝ) := by exact_mod_cast hU
    have hI : (u:ℝ)/1024≤(i:ℝ) := (div_le_iff₀ (by norm_num)).2 (by linarith)
    have hK : (i:ℝ)≤(k:ℝ) := by exact_mod_cast hi
    unfold poissonIntervalFit
    rw [min_eq_right (hI.trans hK),max_eq_right hluR]
    exact (finiteIntDevAt_sound N i u (by omega) hu huN).trans
      (mul_le_mul_of_nonneg_left (countKL_count_right huR hI hK hkN huNR) (by positivity))
  · by_cases he : k=0
    · subst k
      have hf : poissonIntervalFit l u 0=(l:ℝ)/1024 := by
        unfold poissonIntervalFit
        simp [min_eq_left huR.le, max_eq_left (show 0≤(l:ℝ)/1024 by positivity)]
      rw [hf]
      unfold countKL
      have hf0 : poissonDev 0 ((l:ℝ)/1024)≥0 := by simp [poissonDev]; positivity
      simp only [sub_zero, Nat.cast_zero]
      exact mul_nonneg (by positivity)
        (add_nonneg hf0 (poissonDev_nonneg (by positivity) (sub_pos.mpr (hluR.trans_lt huNR))))
    · have hK : 0<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
      have hf : 0<poissonIntervalFit l u k :=
        (lt_min hK huR).trans_le (le_max_right _ _)
      have hfn : poissonIntervalFit l u k < (N:ℝ) :=
        (max_le hluR (min_le_right _ _)).trans_lt huNR
      simpa only [Nat.cast_zero, countKL] using mul_nonneg (show 0 ≤ (2:ℝ)^40 by positivity)
        (add_nonneg (poissonDev_nonneg hK.le hf)
          (poissonDev_nonneg (sub_nonneg.mpr hkN) (sub_pos.mpr hfn)))

#print axioms finiteIntervalDev_sound
end AgrawalIV1
