import SharpKLInwardTinyPGaussian
import SharpKLInwardHighTilt

namespace SharpKL
open Real Set MeasureTheory

private theorem tiny_sqrt_p {p : ℝ} (hp' : p≤(2:ℝ)^(-96:ℤ)) :
    sqrt p≤(2:ℝ)^(-48:ℤ) := by
  have h := sqrt_le_sqrt hp'
  norm_num at h ⊢
  exact h.trans_eq (by
    rw [show sqrt (79228162514264337593543950336:ℝ)=281474976710656 by
        rw [show (79228162514264337593543950336:ℝ)=281474976710656^2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
    norm_num)

private theorem tiny_boundary {p : ℝ} (hp' : p≤(2:ℝ)^(-96:ℤ)) :
    sqrt (2*sqrt p)≤(3/2:ℝ)/16777216 := by
  have h := mul_le_mul_of_nonneg_left (tiny_sqrt_p hp') (show (0:ℝ)≤2 by norm_num)
  apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
  rw [←pow_two, ←pow_two, sq_sqrt (by positivity)]
  norm_num at h ⊢
  linarith only [h]

private theorem sqrt_tiny_sigma {σ : ℝ} (hσ : σ≤288) : sqrt (σ/π)≤17 := by
  have he : (1:ℝ)≤π := by linarith only [pi_gt_three]
  have ht : σ/π≤288 := by
    apply (div_le_iff₀ pi_pos).2
    linarith only [he,hσ]
  apply (sqrt_le_sqrt ht).trans
  apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
  rw [←pow_two,←pow_two,sq_sqrt (by norm_num : (0:ℝ)≤288)]
  norm_num

private theorem jac_t_cont :
    ContinuousOn (fun t : ℝ => jacWeight (1/2) (t^2)) (Icc 0 1) := by
  apply (jacWeight_continuousOn (by norm_num) (by norm_num)).comp (by fun_prop)
  intro u hu
  exact ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ hu.1 hu.2 2⟩

theorem tiny_inward_left_integral {p σ : ℝ} (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ))
    (hσ : 0<σ) (hσ' : σ≤288) :
    2*sqrt (σ/π)*(∫ t in (0:ℝ)..1, inwardLeftG p σ (t^2)*jacWeight (1/2) (t^2)) ≤
      501/1000 := by
  let d := sqrt (2*sqrt p)
  let f := fun t : ℝ => inwardLeftG p σ (t^2)*jacWeight (1/2) (t^2)
  let G := fun t : ℝ => exp (-(23*σ/4)*t^2)
  let M : ℝ := 2*sqrt (σ/π)
  have hd0 : 0≤d := sqrt_nonneg _
  have hdU : d≤(3/2:ℝ)/16777216 := tiny_boundary hp'
  have hd1 : d≤1 := hdU.trans (by norm_num)
  have hM0 : 0≤M := by unfold M; positivity
  have hK : Continuous kernel := by unfold kernel; fun_prop
  have hF : ContinuousOn f (Icc (0:ℝ) 1) := by
    have hz : Continuous (fun t : ℝ => σ*unitUpperKL p (t^2/2)) :=
      continuous_const.mul ((unitUpperKL_continuous p).comp (by fun_prop))
    exact (hK.comp hz).continuousOn.mul jac_t_cont
  have hF₀ : IntervalIntegrable f volume 0 d :=
    (hF.mono (by rw [uIcc_of_le hd0]; exact Icc_subset_Icc_right hd1)).intervalIntegrable
  have hF₁ : IntervalIntegrable f volume d 1 :=
    (hF.mono (by rw [uIcc_of_le hd1]; exact Icc_subset_Icc_left hd0)).intervalIntegrable
  have hFsmall : (∫ t in (0:ℝ)..d, f t)≤d*(exp (-1)*sqrt 2) := by
    have h := intervalIntegral.integral_mono_on hd0 hF₀ (continuous_const.intervalIntegrable _ _)
      (fun t ht => show f t≤exp (-1)*sqrt 2 from
        mul_le_mul (kernel_peak _) (tiny_physical_weight ⟨ht.1,ht.2.trans hd1⟩)
          (jacWeight_nonneg _ _) (exp_pos _).le)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
    exact h.trans_eq (by ring)
  have hE : exp (-1:ℝ)≤1/2 := by
    rw [exp_neg,←one_div]
    apply (div_le_iff₀ (exp_pos _)).2
    linarith only [exp_one_gt_two]
  have hS2 : sqrt (2:ℝ)≤3/2 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
    rw [←pow_two,←pow_two,sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hSM : M≤34 := by unfold M; linarith only [sqrt_tiny_sigma hσ']
  have hSmall := (mul_le_mul_of_nonneg_left hFsmall hM0).trans
    (mul_le_mul hSM
      (mul_le_mul hdU (mul_le_mul hE hS2 (sqrt_nonneg _) (by norm_num))
        (by positivity) (by norm_num)) (by positivity) (by norm_num))
  have hSmall' : M*(∫ t in (0:ℝ)..d, f t)≤1/1000 := hSmall.trans (by norm_num)
  have hFbig : (∫ t in d..1, f t)≤(2*exp (-1)*sqrt 2)*sqrt (π/(23*σ/4))/2 := by
    have hG : Continuous G := by unfold G; fun_prop
    have hC : 0≤2*exp (-1:ℝ)*sqrt 2 := by positivity
    have hh := intervalIntegral.integral_mono_on hd1 hF₁
      ((continuous_const.mul hG).intervalIntegrable _ _) (fun t ht =>
        tiny_left_gaussian_pointwise hp hp' hσ.le ⟨hd0.trans ht.1,ht.2⟩ ht.1)
    change (∫ t in d..1, f t) ≤ ∫ t in d..1,(2*exp (-1)*sqrt 2)*G t at hh
    rw [intervalIntegral.integral_const_mul] at hh
    have hGaussian := mul_le_mul_of_nonneg_left
      (tiny_gaussian_window (b:=23*σ/4) (by positivity) hd0 hd1) hC
    exact hh.trans (hGaussian.trans_eq (by ring))
  have hBig := mul_le_mul_of_nonneg_left hFbig hM0
  have hBig' : M*(∫ t in d..1, f t)≤1/2 := hBig.trans (by
    unfold M
    convert tiny_gaussian_normalized_constant hσ using 1 <;> ring)
  change M*(∫ t in (0:ℝ)..1, f t)≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals hF₀ hF₁,mul_add]
  linarith only [hSmall',hBig']

theorem tiny_inward_right_integral {p σ : ℝ} (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ))
    (hσ : (9/25:ℝ)≤σ) :
    2*sqrt (σ/π)*(∫ t in (0:ℝ)..1, inwardRightG p σ (t^2)*jacWeight (1/2) (t^2)) ≤
      1/10 := by
  let f := fun t : ℝ => inwardRightG p σ (t^2)*jacWeight (1/2) (t^2)
  let c : ℝ := 23/2
  have hs0 : 0≤σ := by linarith only [hσ]
  have hK : Continuous kernel := by unfold kernel; fun_prop
  have hF : ContinuousOn f (Icc (0:ℝ) 1) := by
    have hz : Continuous (fun t : ℝ => σ*unitUpperKL p (1-t^2/2)) :=
      continuous_const.mul ((unitUpperKL_continuous p).comp (by fun_prop))
    exact (hK.comp hz).continuousOn.mul jac_t_cont
  have hInt : (∫ t in (0:ℝ)..1, f t)≤kernel (c*σ)*sqrt 2 := by
    have hFI : IntervalIntegrable f volume 0 1 :=
      (hF.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    have hh := intervalIntegral.integral_mono_on zero_le_one hFI
      (continuous_const.intervalIntegrable _ _) (fun t ht => show f t≤kernel (c*σ)*sqrt 2 from by
        have ht2 : t^2≤1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
        have hs := (tiny_sqrt_p hp').trans (show (2:ℝ)^(-48:ℤ)≤1/2 by norm_num)
        have hr : 1-t^2/2∈Icc (sqrt p) 1 := ⟨by linarith only [ht2,hs],
          by linarith only [sq_nonneg t]⟩
        have hZ := mul_le_mul_of_nonneg_left (inward_tinyP_gate_linear hp hp' hr) hs0
        have hZ' : c*σ≤σ*unitUpperKL p (1-t^2/2) := by
          have h := mul_nonneg hs0 (show 0≤(1:ℝ)-t^2 by linarith only [ht2])
          dsimp [c]
          nlinarith only [hZ,h]
        have hZ1 : 1≤c*σ := by dsimp [c]; linarith only [hσ]
        have hK := kernel_anti hZ1 (hZ1.trans hZ') hZ'
        have hK0 : 0≤kernel (c*σ) := by unfold kernel; positivity
        exact mul_le_mul hK (tiny_physical_weight ht) (jacWeight_nonneg _ _) hK0)
    simpa using hh
  have hprod := mul_le_mul_of_nonneg_left hInt (show 0≤2*sqrt (σ/π) by positivity)
  have hMon := weighted_kernel_anti (show (3/2:ℝ)≤c*(9/25) by norm_num [c])
    (mul_le_mul_of_nonneg_left hσ (show 0≤c by norm_num [c]))
  have hKcmp : sqrt σ*kernel (c*σ)≤sqrt (9/25:ℝ)*kernel (c*(9/25)) := by
    have hc : 0<c := by norm_num [c]
    rw [sqrt_mul hc.le,sqrt_mul hc.le] at hMon
    apply le_of_mul_le_mul_left _ (sqrt_pos.2 hc)
    simpa only [mul_assoc] using hMon
  have he : (50:ℝ)<exp 4 := by
    have hE : (8/3:ℝ)<exp 1 := by linarith only [exp_one_gt_d9]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/3) hE.le 4
    have hEq : exp 4=(exp (1:ℝ))^4 := by
      rw [←Real.exp_nat_mul]
      norm_num
    rw [hEq]
    exact (by norm_num : (50:ℝ)<(8/3)^4).trans_le h
  have h50 : (50:ℝ)≤exp (207/50) := he.le.trans (exp_le_exp.mpr (by norm_num))
  have hKB : kernel (c*(9/25))≤(207/50:ℝ)/50 := by
    unfold c kernel
    rw [show (23/2:ℝ)*(9/25)=207/50 by norm_num,exp_neg]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h50) (by norm_num)
  have hR : sqrt (9/25:ℝ)=3/5 := by
    rw [show (9/25:ℝ)=(3/5)^2 by norm_num,sqrt_sq (by norm_num)]
  have hC : sqrt (2/π)≤1 := by
    have h : (2:ℝ)/π≤1 := (div_le_one pi_pos).2 (by linarith only [pi_gt_three])
    exact (sqrt_le_sqrt h).trans_eq sqrt_one
  have h0 : 0≤sqrt σ*kernel (c*σ) := by unfold kernel; positivity
  have hB : sqrt (2/π)*(sqrt σ*kernel (c*σ))≤(3/5)*((207/50)/50) :=
    (mul_le_mul hC hKcmp h0 (by norm_num)).trans (by
    rw [one_mul,hR]
    exact mul_le_mul_of_nonneg_left hKB (by norm_num))
  apply hprod.trans
  have heq : sqrt (σ/π)*sqrt 2=sqrt (2/π)*sqrt σ := by
    rw [sqrt_div hs0,sqrt_div (by norm_num : (0:ℝ)≤2)] <;> ring
  calc
    _ = 2*(sqrt (2/π)*(sqrt σ*kernel (c*σ))) := by
      linear_combination 2*kernel (c*σ)*heq
    _ ≤ 2*((3/5:ℝ)*((207/50)/50)) := mul_le_mul_of_nonneg_left hB (by norm_num)
    _ ≤ _ := by norm_num

theorem tiny_inward_middle_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ)) (hMass : 512≤(n:ℝ)*p)
    (ha : 0≤a) (hσ : a*(n:ℝ)∈Icc (9/25) 288) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  let B := (n:ℝ)/2
  let σ := a*(n:ℝ)
  let w := jacWeight (1/2)
  let C := exp (-1:ℝ)
  let V := (2*w 1-1)*C
  have hp1 : p≤1/2 := hp'.trans (by norm_num)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hB : 0<B := by unfold B; positivity
  have hσ0 : 0<σ := by dsimp [σ]; linarith only [hσ.1]
  have hL := tiny_inward_left_integral hp hp' hσ0 hσ.2
  have hR := tiny_inward_right_integral hp hp' hσ.1
  have hTr := inward_lattice_to_continuum hn hp hp1 ha
    (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) zero_lt_one
  dsimp only at hTr
  change _≤2*sqrt a*tailKernel (inwardRightZ p σ 0)+sqrt (σ/π)*
    (meshIntegralBudget (inwardLeftG p σ) w B (2*p) 0 C+
      meshIntegralBudget (inwardRightG p σ) w B 1 (tailKernel (inwardRightZ p σ 1)) C) at hTr
  have hBudget (g : ℝ → ℝ) (Y C₀ : ℝ) :
      meshIntegralBudget g w B Y C₀ C≤2*(∫ t in (0:ℝ)..1, g (t^2)*w (t^2))+
        2*sqrt (1/B)*V := by
    unfold meshIntegralBudget V
    apply add_le_add_right
    exact min_le_left _ _
  have hσR : sqrt (σ/π)≤17 := sqrt_tiny_sigma hσ.2
  have hδ : 1/B≤p/256 := by
    apply (div_le_div_iff₀ hB (by norm_num : (0:ℝ)<256)).2
    unfold B
    nlinarith only [hMass]
  have hδr := sqrt_le_sqrt hδ
  have hR16 : sqrt (p/256)=sqrt p/16 := by
    rw [sqrt_div hp.le,show sqrt (256:ℝ)=16 by
      rw [show (256:ℝ)=16^2 by norm_num,sqrt_sq (by norm_num)]]
  rw [hR16] at hδr
  have hδU : sqrt (1/B)≤(1:ℝ)/4503599627370496 := by
    have hs := div_le_div_of_nonneg_right (tiny_sqrt_p hp') (show (0:ℝ)≤16 by norm_num)
    have hs' : sqrt p/16≤(1:ℝ)/4503599627370496 := hs.trans_eq (by norm_num)
    exact hδr.trans hs'
  have hE : C≤1/2 := by
    unfold C
    rw [exp_neg,←one_div]
    apply (div_le_iff₀ (exp_pos _)).2
    linarith only [exp_one_gt_two]
  have hC : 0≤C := (exp_pos _).le
  have hW1 : w 1≤3/2 := by
    have hW := tiny_physical_weight (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    have hS : sqrt (2:ℝ)≤3/2 := by
      apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
      rw [←pow_two,←pow_two,sq_sqrt (by norm_num : (0:ℝ)≤2)]
      norm_num
    simpa only [one_pow,w] using hW.trans hS
  have hW0 : 1≤w 1 := jacWeight_ge_one (p:=1/2) (by norm_num) (by norm_num) ⟨zero_le_one,le_rfl⟩
  have hV0 : 0≤V := by unfold V; exact mul_nonneg (by linarith only [hW0]) hC
  have hV1 : V≤1 := by
    have h := mul_le_mul (show 2*w 1-1≤2 by linarith only [hW1]) hE hC (by norm_num)
    unfold V
    nlinarith only [h]
  have hSum := add_le_add (hBudget (inwardLeftG p σ) (2*p) 0)
    (hBudget (inwardRightG p σ) 1 (tailKernel (inwardRightZ p σ 1)))
  have hUS := mul_le_mul_of_nonneg_left hSum (sqrt_nonneg (σ/π))
  have hErr' := mul_le_mul hσR (mul_le_mul hδU hV1 hV0 (by norm_num))
    (mul_nonneg (sqrt_nonneg _) hV0) (by norm_num)
  have hErr : sqrt (σ/π)*(4*sqrt (1/B)*V)≤1/1000 := by
    nlinarith only [hErr']
  have hTail : tailKernel (inwardRightZ p σ 0)≤C := by
    unfold tailKernel C
    split
    · exact kernel_peak _
    · exact le_rfl
  have han : a≤p := by
    have h := mul_le_mul_of_nonneg_left hMass ha
    have hh := mul_le_mul_of_nonneg_right hσ.2 hp.le
    have hAP : a*512≤288*p := h.trans (by
      rw [←mul_assoc]
      exact hh)
    linarith only [hAP,hp]
  have haR := sqrt_le_sqrt han
  have hAtom' := mul_le_mul (mul_le_mul_of_nonneg_left haR (by norm_num : (0:ℝ)≤2))
    (hTail.trans hE) (tailKernel_nonneg _) (by positivity)
  have hAtom : 2*sqrt a*tailKernel (inwardRightZ p σ 0)≤1/1000 := by
    have hs := tiny_sqrt_p hp'
    norm_num at hs
    nlinarith only [hAtom',hs]
  have hClose : (603/1000:ℝ)<2/exp 1 := by
    apply (lt_div_iff₀ (exp_pos _)).2
    linarith only [exp_one_lt_d9]
  dsimp only [w,σ] at hUS hTr hL hR hErr hAtom
  nlinarith only [hTr,hUS,hL,hR,hErr,hAtom,hClose]

#print axioms tiny_inward_middle_sharp
#print axioms tiny_inward_right_integral
#print axioms tiny_inward_left_integral
end SharpKL
