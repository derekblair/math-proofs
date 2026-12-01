import SharpKLInwardMovingSplit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace SharpKL
open Real Set MeasureTheory

noncomputable def physicalLeft (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  F (t^2/2)*jacWeight (1/2) (t^2)

noncomputable def physicalRight (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  F (1-t^2/2)*jacWeight (1/2) (t^2)

noncomputable def movingLower (p : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  F (meanStep p (u^2/2))*inwardLowerWeight p u

noncomputable def movingUpper (p : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  F (meanStep p (1-u^2/2))*inwardUpperWeight p u

private theorem jac_cont : ContinuousOn (fun t : ℝ => jacWeight (1/2) (t^2)) (Icc 0 1) := by
  apply (jacWeight_continuousOn (by norm_num) (by norm_num)).comp (by fun_prop)
  intro u hu
  exact ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ hu.1 hu.2 2⟩

private theorem physicalLeft_cont {F : ℝ → ℝ} (hF : Continuous F) :
    ContinuousOn (physicalLeft F) (Icc 0 1) :=
  (hF.comp (by fun_prop : Continuous (fun t : ℝ => t^2/2))).continuousOn.mul jac_cont

private theorem physicalRight_cont {F : ℝ → ℝ} (hF : Continuous F) :
    ContinuousOn (physicalRight F) (Icc 0 1) :=
  (hF.comp (by fun_prop : Continuous (fun t : ℝ => 1-t^2/2))).continuousOn.mul jac_cont

theorem moving_lower_first {p : ℝ} (hp : 0<p) (hp' : p≤1/2)
    {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ u in (0:ℝ)..movingSplit p, movingLower p F u) =
      ∫ t in sqrt (2*p)..1, physicalLeft F t := by
  have hs := movingSplit_mem hp hp'
  have hp1 : p<1 := by linarith only [hp']
  have hWithin (t : ℝ) (ht : t∈uIcc 0 (movingSplit p)) :
      t∈Icc 0 (movingSplit p) := by simpa only [uIcc_of_le hs.1] using ht
  have hD (t : ℝ) (_ : t∈uIcc 0 (movingSplit p)) :=
    movingLowLeft_deriv (u:=t) hp hp1.le
  have hDC : ContinuousOn (fun u : ℝ => (1-p)*u/movingLowLeft p u)
      (uIcc 0 (movingSplit p)) := by
    apply ContinuousOn.div (by fun_prop) (by unfold movingLowLeft; fun_prop)
    intro t _
    unfold movingLowLeft
    have ht := mul_nonneg (sub_nonneg.mpr hp1.le) (sq_nonneg t)
    exact (sqrt_pos.2 (by linarith only [ht,hp])).ne'
  have hImg : movingLowLeft p '' uIcc 0 (movingSplit p) ⊆ Icc (0:ℝ) 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact movingLowLeft_mem hp hp' (hWithin t ht)
  have hSub := intervalIntegral.integral_comp_mul_deriv' hD hDC
    ((physicalLeft_cont hF).mono hImg)
  rw [movingLowLeft_zero,movingLeft_split hp hp'] at hSub
  rw [←hSub]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' := hWithin t ht
  have ht1 : t∈Icc (0:ℝ) 1 := ⟨ht'.1,ht'.2.trans hs.2⟩
  have hSq : movingLowLeft p t ^ 2/2=meanStep p (t^2/2) := by
    rw [movingLowLeft_sq hp hp1.le]; ring
  simp only [Function.comp_apply,physicalLeft,movingLower,hSq,mul_assoc]
  rw [movingLowLeft_jac hp hp1 ht1]

theorem moving_upper_full {p : ℝ} (hp : 0<p) (hp' : p≤1/2)
    {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ u in (0:ℝ)..1, movingUpper p F u) =
      ∫ t in (0:ℝ)..sqrt (1-p), physicalRight F t := by
  have hp1 : p<1 := by linarith only [hp']
  have hImg : movingHighRight p '' uIcc 0 1 ⊆ Icc (0:ℝ) 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact movingHighRight_mem hp.le (by simpa only [uIcc_of_le zero_le_one] using ht)
  have hSub := intervalIntegral.integral_comp_mul_deriv'
    (fun t (_ : t∈uIcc (0:ℝ) 1) => movingHighRight_deriv p t)
    continuousOn_const ((physicalRight_cont hF).mono hImg)
  rw [movingHighRight_zero,(movingRight_one p).2] at hSub
  rw [←hSub]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht1 : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hSq : 1-movingHighRight p t ^ 2/2=meanStep p (1-t^2/2) := by
    rw [movingHighRight_sq hp1.le]; ring
  simp only [Function.comp_apply,physicalRight,movingUpper,hSq,mul_assoc]
  rw [movingHighRight_jac hp.le hp1.le ht1]

theorem moving_lower_second {p : ℝ} (hp : 0<p) (hp' : p≤1/2)
    {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ u in movingSplit p..1, movingLower p F u) =
      ∫ t in sqrt (1-p)..1, physicalRight F t := by
  have hs := movingSplit_mem hp hp'
  have hp1 : p<1 := by linarith only [hp']
  have hWithin (t : ℝ) (ht : t∈uIcc (movingSplit p) 1) :
      t∈Icc (movingSplit p) 1 := by simpa only [uIcc_of_le hs.2] using ht
  have hU (t : ℝ) (ht : t∈uIcc (movingSplit p) 1) :
      t∈Icc (0:ℝ) 1 := ⟨hs.1.trans (hWithin t ht).1,(hWithin t ht).2⟩
  have hD (t : ℝ) (ht : t∈uIcc (movingSplit p) 1) :=
    movingLowRight_deriv hp1 (hU t ht)
  have hDC : ContinuousOn (fun u : ℝ => -(1-p)*u/movingLowRight p u)
      (uIcc (movingSplit p) 1) := by
    apply ContinuousOn.div (by fun_prop) (by unfold movingLowRight; fun_prop)
    intro t ht
    unfold movingLowRight
    have ht2 : t^2≤1 := by simpa using pow_le_pow_left₀ (hU t ht).1 (hU t ht).2 2
    exact (sqrt_pos.2 (mul_pos (sub_pos.mpr hp1) (by linarith only [ht2]))).ne'
  have hImg : movingLowRight p '' uIcc (movingSplit p) 1 ⊆ Icc (0:ℝ) 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact movingLowRight_mem hp' (hWithin t ht)
  have hSub := intervalIntegral.integral_comp_mul_deriv' hD hDC
    ((physicalRight_cont hF).mono hImg)
  rw [movingRight_split hp',(movingRight_one p).1,intervalIntegral.integral_symm (f:=physicalRight F) (sqrt (1-p)) 1] at hSub
  apply neg_injective
  rw [←hSub,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  have hSq : 1-movingLowRight p t ^ 2/2=meanStep p (t^2/2) := by
    rw [movingLowRight_sq hp1.le (hU t ht)]; ring
  simp only [Function.comp_apply,physicalRight,movingLower,hSq,neg_mul,neg_div,mul_neg,mul_assoc]
  rw [movingLowRight_jac hp hp1 (hU t ht)]

#print axioms moving_lower_first
#print axioms moving_lower_second
#print axioms moving_upper_full
/-- The physical fixed-half integrals equal the mean-moving half integrals.
The zero gate removes the initial physical interval on the left. -/
theorem moving_integral_assembly {p : ℝ} (hp : 0<p) (hp' : p≤1/2)
    {F : ℝ → ℝ} (hF : Continuous F) (hzero : ∀ r≤p, F r=0) :
    (∫ t in (0:ℝ)..1, physicalLeft F t)+(∫ t in (0:ℝ)..1, physicalRight F t) =
    (∫ u in (0:ℝ)..1, movingLower p F u)+(∫ u in (0:ℝ)..1, movingUpper p F u) := by
  have hs := movingSplit_mem hp hp'
  have hp1 : p<1 := by linarith only [hp']
  have hl : sqrt (2*p)∈Icc (0:ℝ) 1 :=
    ⟨sqrt_nonneg _,(sqrt_le_sqrt (show 2*p≤(1:ℝ) by linarith only [hp'])).trans_eq sqrt_one⟩
  have hr : sqrt (1-p)∈Icc (0:ℝ) 1 :=
    ⟨sqrt_nonneg _,(sqrt_le_sqrt (show 1-p≤(1:ℝ) by linarith only [hp])).trans_eq sqrt_one⟩
  have hzeroInt : (∫ t in (0:ℝ)..sqrt (2*p), physicalLeft F t)=0 := by
    calc
      (∫ t in (0:ℝ)..sqrt (2*p), physicalLeft F t) = (∫ _ in (0:ℝ)..sqrt (2*p), (0:ℝ)) := ?_
      _ = 0 := by simp
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t∈Icc (0:ℝ) (sqrt (2*p)) := by simpa only [uIcc_of_le hl.1] using ht
    have hq := pow_le_pow_left₀ ht'.1 ht'.2 2
    rw [sq_sqrt (by positivity : 0≤2*p)] at hq
    simp [physicalLeft,hzero _ (by linarith only [hq] : t^2/2≤p)]
  have hLeftA : IntervalIntegrable (physicalLeft F) volume 0 (sqrt (2*p)) :=
    ((physicalLeft_cont hF).mono (by rw [uIcc_of_le hl.1]; exact Icc_subset_Icc_right hl.2)).intervalIntegrable
  have hLeftB : IntervalIntegrable (physicalLeft F) volume (sqrt (2*p)) 1 :=
    ((physicalLeft_cont hF).mono (by rw [uIcc_of_le hl.2]; exact Icc_subset_Icc_left hl.1)).intervalIntegrable
  have hRightA : IntervalIntegrable (physicalRight F) volume 0 (sqrt (1-p)) :=
    ((physicalRight_cont hF).mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable
  have hRightB : IntervalIntegrable (physicalRight F) volume (sqrt (1-p)) 1 :=
    ((physicalRight_cont hF).mono (by rw [uIcc_of_le hr.2]; exact Icc_subset_Icc_left hr.1)).intervalIntegrable
  have hLowerC : ContinuousOn (movingLower p F) (Icc (0:ℝ) 1) := by
    unfold movingLower inwardLowerWeight inwardLowerWeightSq
    apply (hF.comp (by unfold meanStep; fun_prop)).continuousOn.mul
    apply Real.continuous_sqrt.comp_continuousOn
    apply ContinuousOn.div
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro u _
      have hn := mul_nonneg (sub_nonneg.mpr hp1.le) (sq_nonneg u)
      linarith only [hn,hp]
    · fun_prop
    · intro u hu
      have hn : u^2≤1 := by simpa using pow_le_pow_left₀ hu.1 hu.2 2
      linarith only [hn]
  have hMoveA : IntervalIntegrable (movingLower p F) volume 0 (movingSplit p) :=
    (hLowerC.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
  have hMoveB : IntervalIntegrable (movingLower p F) volume (movingSplit p) 1 :=
    (hLowerC.mono (by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1)).intervalIntegrable
  rw [←intervalIntegral.integral_add_adjacent_intervals hLeftA hLeftB,hzeroInt,zero_add,
    ←intervalIntegral.integral_add_adjacent_intervals hRightA hRightB,
    ←intervalIntegral.integral_add_adjacent_intervals hMoveA hMoveB,
    moving_lower_first hp hp' hF,moving_lower_second hp hp' hF,moving_upper_full hp hp' hF]
  abel

theorem inward_gated_moving_integrals {p σ : ℝ} (hp : 0<p) (hp' : p≤1/2) :
    (∫ t in (0:ℝ)..1, inwardLeftG p σ (t^2)*jacWeight (1/2) (t^2))+
    (∫ t in (0:ℝ)..1, inwardRightG p σ (t^2)*jacWeight (1/2) (t^2)) =
    (∫ u in (0:ℝ)..1, kernel (σ*unitUpperKL p (meanStep p (u^2/2)))*inwardLowerWeight p u)+
    (∫ u in (0:ℝ)..1, kernel (σ*unitUpperKL p (meanStep p (1-u^2/2)))*inwardUpperWeight p u) := by
  let F (r : ℝ) := kernel (σ*unitUpperKL p r)
  have hF : Continuous F := (show Continuous kernel by unfold kernel; fun_prop).comp
    (continuous_const.mul (unitUpperKL_continuous p))
  have hzero (r : ℝ) (hr : r≤p) : F r=0 := by
    simp [F,unitUpperKL,max_eq_left hr,unitKL_at_mean,kernel]
  exact moving_integral_assembly hp hp' hF hzero

#print axioms moving_integral_assembly
#print axioms inward_gated_moving_integrals
end SharpKL
