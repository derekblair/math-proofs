import SharpKLBinomialTilt
import SharpKLLog48
import SharpKLBandDispatch
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpKL
open Real

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
private theorem log_2_values : logDirected48 2 1 64 = (195103586505159,195103586505176) := by decide
private theorem log_p_values : logDirected48 32 15 64 = (213269565239295,213269565239329) := by decide
private theorem log_q_values : logDirected48 32 17 64 = (178039272491289,178039272491306) := by decide
private theorem cap1_value : bandCap18 0 134610944 = 1274 := by decide
private theorem cap2_value : bandCap18 44655575040 52067827712 = 92901 := by decide

private theorem log_half : log (1/2:ℝ) = -log 2 := by
  rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,log_inv]
private theorem log_pLo : log (15/32:ℝ) = -log (32/15:ℝ) := by
  rw [show (15/32:ℝ)=(32/15:ℝ)⁻¹ by norm_num,log_inv]
private theorem log_qLo : log (17/32:ℝ) = -log (32/17:ℝ) := by
  rw [show (17/32:ℝ)=(32/17:ℝ)⁻¹ by norm_num,log_inv]

private theorem score21 (p : ℝ) :
    binScore 2 1 p = -2*log 2-log p-log (1-p) := by
  norm_num [binScore,scoreFun]
  rw [log_half]
  ring

private theorem score22 (p : ℝ) : binScore 2 2 p = -2*log p := by
  norm_num [binScore,scoreFun]

theorem two_count_census_box {p a : ℝ}
    (hpLo : (15/32:ℝ) ≤ p) (hpHi : p ≤ 1/2)
    (haLo : (15/16:ℝ) ≤ a) (haHi : a ≤ 1) :
    2*sqrt a * ((1/2:ℝ)*kernel (a*binScore 2 1 p)+kernel (a*binScore 2 2 p))
      ≤ (735:ℝ)/1000 := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hpLo
  have hp1 : p < 1 := lt_of_le_of_lt hpHi (by norm_num)
  have ha0 : 0 ≤ a := le_trans (by norm_num) haLo
  have hP1 : (2:ℝ)*p ≤ 1 := by linarith
  have hP2 : (2:ℝ)*p ≤ 2 := by linarith
  have hD10 : 0 ≤ binScore 2 1 p := binScore_nonneg_signed (by decide)
    (by decide) hp0 hp1 (by simpa using hP1)
  have hD20 : 0 ≤ binScore 2 2 p := binScore_nonneg_signed (by decide)
    (by decide) hp0 hp1 (by simpa using hP2)
  have h2 := logDirected48_sound (P:=2) (Q:=1) (fuel:=64) (by decide) (by decide) (by decide)
  have hp := logDirected48_sound (P:=32) (Q:=15) (fuel:=64) (by decide) (by decide) (by decide)
  have hq := logDirected48_sound (P:=32) (Q:=17) (fuel:=64) (by decide) (by decide) (by decide)
  rw [log_2_values] at h2
  rw [log_p_values] at hp
  rw [log_q_values] at hq
  norm_num [logScale48] at h2 hp hq
  have upper1 : binScore 2 1 p ≤ (134610944:ℝ)/(bandScale35:ℝ) := by
    calc
      _ ≤ binScore 2 1 (15/32) := binScore_antitone (by decide)
        (by norm_num) hpLo hp1 (by simpa using hP1)
      _ ≤ _ := by
        rw [score21,show (1:ℝ)-15/32=17/32 by norm_num,log_pLo,log_qLo]
        norm_num [bandScale35]
        linarith only [h2.1,hp.2,hq.2]
  have upper2 : binScore 2 2 p ≤ (52067827712:ℝ)/(bandScale35:ℝ) := by
    calc
      _ ≤ binScore 2 2 (15/32) := binScore_antitone (by decide)
        (by norm_num) hpLo hp1 (by simpa using hP2)
      _ ≤ _ := by
        rw [score22,log_pLo]
        norm_num [bandScale35]
        linarith only [hp.2]
  have lower2 : (2*195103586505159:ℝ)/281474976710656 ≤ binScore 2 2 p := by
    calc
      _ ≤ 2*log 2 := by linarith only [h2.1]
      _ = binScore 2 2 (1/2) := by rw [score22,log_half]; ring
      _ ≤ _ := binScore_antitone (by decide) hp0 hpHi (by norm_num) (by norm_num)
  have z1lo : (0:ℝ)/(bandScale35:ℝ) ≤ a*binScore 2 1 p := by
    simp only [zero_div]
    exact mul_nonneg ha0 hD10
  have z1hi : a*binScore 2 1 p ≤ (134610944:ℝ)/(bandScale35:ℝ) :=
    (mul_le_of_le_one_left hD10 haHi).trans upper1
  have z2lo : (44655575040:ℝ)/(bandScale35:ℝ) ≤ a*binScore 2 2 p := by
    calc
      _ ≤ (15/16)*(2*195103586505159/281474976710656) := by norm_num [bandScale35]
      _ ≤ _ := mul_le_mul haLo lower2 (by norm_num) ha0
  have z2hi : a*binScore 2 2 p ≤ (52067827712:ℝ)/(bandScale35:ℝ) :=
    (mul_le_of_le_one_left hD20 haHi).trans upper2
  have c1 := bandCap18_sound (L:=0) (U:=134610944) (by simpa using z1lo) (by simpa using z1hi)
  have c2 := bandCap18_sound (L:=44655575040) (U:=52067827712) (by simpa using z2lo) (by simpa using z2hi)
  rw [cap1_value] at c1
  rw [cap2_value] at c2
  norm_num [capScale18] at c1 c2
  have hn1 : 0 ≤ kernel (a*binScore 2 1 p) :=
    mul_nonneg (mul_nonneg ha0 hD10) (exp_pos _).le
  have hn2 : 0 ≤ kernel (a*binScore 2 2 p) :=
    mul_nonneg (mul_nonneg ha0 hD20) (exp_pos _).le
  have hnn : 0 ≤ (1/2:ℝ)*kernel (a*binScore 2 1 p)+kernel (a*binScore 2 2 p) :=
    add_nonneg (mul_nonneg (by norm_num) hn1) hn2
  have hs : sqrt a ≤ 1 := by simpa using Real.sqrt_le_sqrt haHi
  calc
    _ ≤ 2*((1/2:ℝ)*kernel (a*binScore 2 1 p)+kernel (a*binScore 2 2 p)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hs]) hnn
    _ ≤ _ := by linarith only [c1,c2]

#print axioms two_count_census_box

open scoped BigOperators

theorem two_count_original_signed_box {p a : ℝ}
    (hpLo : (15/32:ℝ) ≤ p) (hpHi : p ≤ 1/2)
    (haLo : (15/16:ℝ) ≤ a) (haHi : a ≤ 1) :
    2*a*sqrt a * (∑ k ∈ Finset.range 3, if (2:ℝ)*p < (k:ℝ) then
      actualMass 2 k p * binScore 2 k p * exp ((1-a)*binScore 2 k p) else 0)
    ≤ (735:ℝ)/1000 := by
  let T := fun k : Nat => if (2:ℝ)*p < (k:ℝ) then
      actualMass 2 k p * binScore 2 k p * exp ((1-a)*binScore 2 k p) else 0
  have hp : 0 < p := by linarith
  have hp' : p < 1 := by linarith
  have ha : 0 ≤ a := by linarith
  have hT : ∑ k ∈ Finset.range 3, T k = T 0 + T 1 + T 2 := by
    simp [Finset.sum_range_succ]
  have hT0 : T 0 = 0 := by
    have h : ¬ (2:ℝ)*p < 0 := not_lt.mpr (by positivity)
    simp [T,h]
  have hm1 : fittedMass 2 1 = (1/2:ℝ) := by norm_num [fittedMass,show (2:Nat).choose 1=2 by decide]
  have hm2 : fittedMass 2 2 = 1 := fittedMass_endpoint (by decide)
  have hD1 : 0 ≤ binScore 2 1 p := binScore_nonneg_signed (by decide)
    (by decide) hp hp' (by norm_num; linarith)
  have hT1 : T 1 ≤ (1/2:ℝ)*binScore 2 1 p * exp (-a*binScore 2 1 p) := by
    dsimp [T]
    split
    · rw [fitted_tilt_term (by decide) hp hp' a,hm1]
    · exact mul_nonneg (mul_nonneg (by norm_num) hD1) (exp_pos _).le
  have hT2 : T 2 = binScore 2 2 p * exp (-a*binScore 2 2 p) := by
    have h : (2:ℝ)*p < (2:ℝ) := by linarith
    simp only [T,Nat.cast_ofNat,ite_eq_left h]
    rw [fitted_tilt_term (by decide) hp hp' a,hm2, one_mul]
  change 2*a*sqrt a * (∑ k ∈ Finset.range 3, T k) ≤ _
  rw [hT,hT0,zero_add,hT2]
  calc
    _ ≤ 2*a*sqrt a * ((1/2:ℝ)*binScore 2 1 p*exp (-a*binScore 2 1 p) +
        binScore 2 2 p*exp (-a*binScore 2 2 p)) :=
      mul_le_mul_of_nonneg_left (add_le_add hT1 le_rfl) (by positivity)
    _ = 2*sqrt a*((1/2:ℝ)*kernel (a*binScore 2 1 p)+kernel (a*binScore 2 2 p)) := by
      unfold kernel
      simp only [neg_mul]
      ring
    _ ≤ _ := two_count_census_box hpLo hpHi haLo haHi

#print axioms two_count_original_signed_box

end SharpKL
