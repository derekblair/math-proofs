import SharpKLInwardNearCounts

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

/-- The normalized derivative partitions exactly at a reflected clip,
including equality in the far contribution. -/
theorem inward_high_partition {n : ℕ} (hn : 0<n) {p a T : ℝ}
    (hp : 0<p) (hp' : p<1) (hT : 0≤T) :
    let b := 1-p
    2*a*sqrt a*deriv (signedMoment n p) (1-a) =
      2*sqrt a*inwardFarMass n p a (1-clipProb b T)+
        2*sqrt a*inwardReflectedNearMass n b a T := by
  dsimp only
  let b := 1-p
  let B := (n:ℝ)*b
  let m := ⌊B⌋₊
  let c := clipProb b T
  let k := ⌊(n:ℝ)*c⌋₊+1
  let F := fun j => inwardReflectedNearTerm n j b a
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hb : 0<b := by dsimp [b]; linarith only [hp']
  have hb1 : b<1 := by dsimp [b]; linarith only [hp]
  have hB : 0<B := mul_pos hnR hb
  have hc : 0<c := clipProb_pos hb hb1 T
  have hcb : c≤b := clipProb_le_mean hb hb1 hT
  have hm : (m:ℝ)≤B := Nat.floor_le hB.le
  have hmN : m<n := by
    have hlt : B<(n:ℝ) := by
      simpa only [B,mul_one] using mul_lt_mul_of_pos_left hb1 hnR
    exact_mod_cast hm.trans_lt hlt
  have hk : k≤m+1 := by
    exact Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left hcb hnR.le)) 1
  have hidx (j : ℕ) : c<(j:ℝ)/(n:ℝ) ↔ k≤j := by
    rw [lt_div_iff₀ hnR,mul_comm c (n:ℝ),←Nat.floor_lt (mul_nonneg hnR.le hc.le)]
    rfl
  have hr (j : ℕ) (hj : j≤n) :
      ((n-j:ℕ):ℝ)/(n:ℝ)=1-(j:ℝ)/(n:ℝ) := by
    rw [Nat.cast_sub hj]
    field_simp [hnR.ne']
  have hterm (j : ℕ) (hj : j≤n) :
      fittedMass n (n-j)*gatedKernel n (n-j) p a=F j := by
    have hpB : p=1-b := by dsimp [b]; ring
    rw [fitted_mass_reflect hj,gatedKernel_to_continuum hn (Nat.sub_le _ _),hr j hj]
    unfold F inwardReflectedNearTerm
    rw [hpB,←unitLowerKL_reflect]
  have hFar : inwardFarMass n p a (1-c) = ∑ j ∈ Finset.range k,F j := by
    unfold inwardFarMass
    rw [←Finset.sum_range_reflect _ (n+1)]
    simp only [Nat.add_sub_cancel_right]
    symm
    refine (Finset.sum_congr rfl ?_).trans
      (Finset.sum_subset (Finset.range_mono (show k≤n+1 by omega)) ?_)
    ·
      intro j hj
      have hjn : j≤n := by have hj' := Finset.mem_range.mp hj; omega
      have hlt : j<k := Finset.mem_range.mp hj
      have hle : (j:ℝ)/(n:ℝ)≤c := le_of_not_gt (fun h => (not_le_of_gt hlt) ((hidx j).mp h))
      rw [hr j hjn,ite_eq_left (by linarith only [hle]),hterm j hjn]
    · intro j hj hj'
      have hjn : j≤n := by have h := Finset.mem_range.mp hj; omega
      have hh := (hidx j).mpr (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj'))
      rw [hr j hjn,ite_eq_right (by linarith only [hh])]
  have hR : (∑ j ∈ Finset.range (n+1), fittedMass n j*gatedKernel n j p a)
      = ∑ j ∈ Finset.range (n+1), F j := by
    rw [←Finset.sum_range_reflect (fun j => fittedMass n j*gatedKernel n j p a) (n+1)]
    simp only [Nat.add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro j hj
    exact hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hCut : (∑ j ∈ Finset.range (n+1), F j) = ∑ j ∈ Finset.range (m+1), F j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hmj : m<j := by
      by_contra h
      exact hj (Finset.mem_range.mpr (by omega))
    have hB' : B<(j:ℝ) := (Nat.floor_lt hB.le).mp hmj
    have hJ : b≤(j:ℝ)/(n:ℝ) := (le_div_iff₀ hnR).2 (by
      simpa only [B,mul_comm] using hB'.le)
    simp only [F,inwardReflectedNearTerm,unitLowerKL,min_eq_left hJ,unitKL_at_mean,mul_zero,kernel,zero_mul]
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv,original_to_fitted hn hp hp',hR,hCut,hFar,←mul_add]
  have hKm : k+(m+1-k)=m+1 := by omega
  conv_lhs => rw [←hKm,Finset.sum_range_add]
  rfl

theorem inward_scaled_mesh_budget {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (ha : 0≤a) (ha' : a≤1) (hB : 512≤(n:ℝ)*p) :
    sqrt (2*(a*(n:ℝ))/π) * (1/(n:ℝ)) *
      (2*(sqrt (((p/2)*exp (-1))))⁻¹*exp (-1))≤62/1000 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hV : 0<(p/2)*exp (-1) := by positivity
  have hExp : (2718/1000:ℝ)≤exp 1 := by linarith only [exp_one_gt_d9]
  have hPi : (3:ℝ)≤π := pi_gt_three.le
  have hSquare : (sqrt (2*(a*(n:ℝ))/π)*(1/(n:ℝ))*
      (2*(sqrt (((p/2)*exp (-1))))⁻¹*exp (-1)))^2 ≤
      (16:ℝ)/(3*(2718/1000)*512) := by
    simp only [mul_pow,div_pow,inv_pow,one_pow,sq_sqrt (by positivity : 0≤2*(a*(n:ℝ))/π),
      sq_sqrt hV.le]
    have hDen : (3:ℝ)*(2718/1000)*512≤π*exp 1*((n:ℝ)*p) := by
      apply mul_le_mul _ hB (by norm_num) (by positivity)
      exact mul_le_mul hPi hExp (by norm_num) pi_pos.le
    have hInv : (((p/2)*exp (-1)))⁻¹ ≤ 2*exp 1/p := by
      apply le_of_eq
      rw [exp_neg]
      field_simp [hp.ne',(exp_pos (1:ℝ)).ne']
    have heq : (2*(a*(n:ℝ))/π)*(1/(n:ℝ)^2)*
        ((2:ℝ)^2*(2*exp 1/p)*exp (-1)^2) = 16*a/(π*exp 1*((n:ℝ)*p)) := by
      rw [exp_neg]
      field_simp [hnR.ne',hp.ne',pi_pos.ne',(exp_pos (1:ℝ)).ne']
      ring
    calc
      _ ≤ (2*(a*(n:ℝ))/π)*(1/(n:ℝ)^2)*
        ((2:ℝ)^2*(2*exp 1/p)*exp (-1)^2) := by
        gcongr
      _ = _ := heq
      _ ≤ 16/(3*(2718/1000)*512) :=
        div_le_div₀ (show (0:ℝ)≤16 by norm_num)
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha' (show (0:ℝ)≤16 by norm_num))
          (by norm_num) hDen
  apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
  rw [←pow_two,←pow_two (62/1000:ℝ)]
  exact hSquare.trans (by norm_num)


/-- Assemble a high-tilt clip once its continuum, variance and far rate
are verified. -/
theorem inward_high_assemble {n : ℕ} (hn : 0<n) {p a T : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (ha' : a≤1)
    (hMass : 512≤(n:ℝ)*p) (hσ : 288≤a*(n:ℝ)) (hT : 0≤T)
    (hRate : (13/400:ℝ)≤unitUpperKL p (inwardClipProb p T))
    (hV : (p/2)*exp (-1)≤clipVar (1-p) T)
    (hI : (∫ t in (0:ℝ)..T, sqrt (2*(a*(n:ℝ))/π)*
        sqrt (clipVar (1-p) t)*kernel ((a*(n:ℝ))*clipKL (1-p) t))≤3/5) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hp1 : p<1 := by linarith only [hp']
  have hb : 0<1-p := by linarith only [hp']
  have hb1 : 1-p<1 := by linarith only [hp]
  have hbh : 1/2≤1-p := by linarith only [hp']
  have hNR := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg n : (0:ℝ)≤n)
  have hN : 1024≤n := by
    exact_mod_cast (show (1024:ℝ)≤n by linarith only [hNR,hMass])
  have hR := inwardClip_mem hp hp1 hT
  have hF := inward_far_counts_bound hN hp hp1 ha
    (show inwardClipProb p T∈Icc (0:ℝ) 1 from ⟨hp.le.trans hR.1,hR.2⟩) hσ hRate
  have hv0 : 0<(p/2)*exp (-1) := by positivity
  have hP := inward_reflected_near_transfer hn hbh hb1 ha hT hv0
    (fun _ hr => inward_near_variance_lower hp hp' hr hV)
  rw [near_continuum_subst hb hb1 hT] at hP
  have hM := inward_scaled_mesh_budget hn hp ha ha' hMass
  have hEq := inward_high_partition (a:=a) hn hp hp1 hT
  dsimp only at hEq
  rw [hEq]
  change 2*sqrt a*inwardFarMass n p a (inwardClipProb p T)+
    2*sqrt a*inwardReflectedNearMass n (1-p) a T≤_
  have hC : (711/1000:ℝ)<2/exp 1 := by
    apply (lt_div_iff₀ (exp_pos _)).2
    linarith only [exp_one_lt_d9]
  linarith only [hF,hP,hM,hI,hC]

theorem inward_high_sample_tilt {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (ha' : a≤1)
    (hMass : 512≤(n:ℝ)*p) (hσ : 288≤a*(n:ℝ)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hb : 0<1-p := by linarith only [hp']
  have hb1 : 1-p<1 := by linarith only [hp]
  have hσ0 : 0≤a*(n:ℝ) := by positivity
  by_cases hq : p≤1/4
  · have hT := inwardHalfTime_nonneg hp hp'
    have hE : inwardClipProb p (inwardHalfTime p)=1/2 := by
      unfold inwardClipProb
      rw [clipProb_at_inwardHalfTime hp (by linarith only [hp'])]
      norm_num
    have hRate : (13/400:ℝ)≤unitUpperKL p (inwardClipProb p (inwardHalfTime p)) := by
      rw [hE]
      exact (by norm_num : (13/400:ℝ)≤1/8).trans (inward_half_clip_rate hp hq)
    have hV0 := inward_clip_var_lower_to_half hp hp' hT le_rfl
    have hv : (p/2)*exp (-1)≤clipVar (1-p) (inwardHalfTime p) := by
      have h := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (show (-1:ℝ)≤0 by norm_num))
        (show 0≤p/2 by positivity)
      exact h.trans (by simpa only [mul_one] using hV0)
    exact inward_high_assemble hn hp hp' ha ha' hMass hσ hT hRate hv
      ((inward_logit_integral_to_half hp hp' hσ0).trans (by norm_num))
  · exact inward_high_assemble hn hp hp' ha ha' hMass hσ (show (0:ℝ)≤1 by norm_num)
      (inward_logit_clip_rate (le_of_not_ge hq) hp')
      (inward_clip_var_exp_lower hp hp' (show (0:ℝ)≤1 by norm_num))
      (clip_logit_integral_bound hb hb1 hσ0)

#print axioms inward_high_sample_tilt

#print axioms inward_high_partition
end SharpKL

