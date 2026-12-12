import SharpKLOutwardNearVariation

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

noncomputable def outwardFailureTerm (n j : ℕ) (p a : ℝ) : ℝ :=
    fittedMass n j*kernel ((a*(n:ℝ))*unitLowerKL p ((j:ℝ)/(n:ℝ)))

noncomputable def outwardNearMass (n : ℕ) (p a : ℝ) : ℝ :=
    ∑ j ∈ Finset.range (⌊(n:ℝ)*p⌋₊+1),
      if clipProb p 1 < (j:ℝ)/(n:ℝ) then outwardFailureTerm n j p a else 0

private theorem outwardFailure_reflect {n j : ℕ} (hn : 0<n) (hjn : j≤n) (p a : ℝ) :
    fittedMass n (n-j)*gatedKernel n (n-j) (1-p) a = outwardFailureTerm n j p a := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hR : ((n-j:ℕ):ℝ)/(n:ℝ)=1-(j:ℝ)/(n:ℝ) := by
    rw [Nat.cast_sub hjn]
    field_simp [hnR.ne']
  unfold outwardFailureTerm
  rw [fitted_mass_reflect hjn,gatedKernel_to_continuum hn (Nat.sub_le _ _),hR,←unitLowerKL_reflect]

theorem outward_failure_partition {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) =
      2*sqrt a*outwardFarMass n p a + 2*sqrt a*outwardNearMass n p a := by
  let B := (n:ℝ)*p
  let m := ⌊B⌋₊
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hB : 0<B := by dsimp [B]; positivity
  have hm : (m:ℝ)≤B := Nat.floor_le hB.le
  have hBn : B<(n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hp' hnR.le
    dsimp [B]
    linarith only [hh,hnR]
  have hmn : m<n := by exact_mod_cast hm.trans_lt hBn
  have h01 : 0<1-p := by linarith only [hp']
  have h10 : 1-p<1 := by linarith only [hp]
  rw [(signedMoment_hasDerivAt n (1-p) (1-a)).deriv,original_to_fitted hn h01 h10]
  have hR : (∑ j ∈ Finset.range (n+1), fittedMass n j*gatedKernel n j (1-p) a)
      = ∑ j ∈ Finset.range (n+1), outwardFailureTerm n j p a := by
    rw [←Finset.sum_range_reflect (fun j => fittedMass n j*gatedKernel n j (1-p) a) (n+1)]
    simp only [Nat.add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro j hj
    exact outwardFailure_reflect hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) p a
  have hCut : (∑ j ∈ Finset.range (n+1), outwardFailureTerm n j p a) =
      ∑ j ∈ Finset.range (m+1), outwardFailureTerm n j p a := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hmj : m<j := by
      by_contra h
      exact hj (Finset.mem_range.mpr (by omega))
    have hB' : B<(j:ℝ) := (Nat.floor_lt hB.le).mp hmj
    have hJ : p≤(j:ℝ)/(n:ℝ) := (le_div_iff₀ hnR).2 (by
      simpa only [B,mul_comm] using hB'.le)
    simp only [outwardFailureTerm,unitLowerKL,min_eq_left hJ,unitKL_at_mean,mul_zero,kernel,zero_mul]
  rw [hR,hCut,←mul_add]
  congr 1
  unfold outwardFarMass outwardNearMass
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (j:ℝ)/(n:ℝ)≤clipProb p 1
  · rw [ite_eq_left hj,ite_eq_right (not_lt.mpr hj),add_zero]
    rfl
  · rw [ite_eq_right hj,ite_eq_left (lt_of_not_ge hj),zero_add]

private theorem outwardNearMass_shift {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) :
    let m := ⌊(n:ℝ)*p⌋₊
    let k := ⌊(n:ℝ)*clipProb p 1⌋₊+1
    outwardNearMass n p a =
      ∑ i ∈ Finset.range (m+1-k), outwardFailureTerm n (k+i) p a := by
  dsimp only
  let m := ⌊(n:ℝ)*p⌋₊
  let k := ⌊(n:ℝ)*clipProb p 1⌋₊+1
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hp1 : p<1 := by linarith only [hp']
  have hr0 : 0<clipProb p 1 := clipProb_pos hp hp1 1
  have hrp := clipProb_le_mean (t:=1) hp hp1 (by norm_num)
  have hk : k≤m+1 :=
    Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left hrp hnR.le)) 1
  have hG (j : ℕ) : clipProb p 1<(j:ℝ)/(n:ℝ) ↔ k≤j := by
    rw [lt_div_iff₀ hnR, mul_comm (clipProb p 1) (n:ℝ),
      ←Nat.floor_lt (show 0≤(n:ℝ)*clipProb p 1 by positivity)]
    rfl
  unfold outwardNearMass
  change (∑ j ∈ Finset.range (m+1), _) = _
  conv_lhs => rw [←show k+(m+1-k)=m+1 by omega,Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range k,
      if clipProb p 1<(j:ℝ)/(n:ℝ) then outwardFailureTerm n j p a else 0)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [ite_eq_right (fun h => (not_le_of_gt (Finset.mem_range.mp hj)) ((hG j).mp h))]
  rw [hz,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [ite_eq_left ((hG (k+i)).mpr (Nat.le_add_right k i))]

theorem outward_near_counts_bound {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (ha' : a≤1) (hB : 512≤(n:ℝ)*p) :
    2*sqrt a*outwardNearMass n p a≤3/5+62/1000 := by
  let m := ⌊(n:ℝ)*p⌋₊
  let k := ⌊(n:ℝ)*clipProb p 1⌋₊+1
  let d := m+1-k
  let x := fun i : ℕ => ((k+i:ℕ):ℝ)/(n:ℝ)
  let σ := a*(n:ℝ)
  let f := nearDensity p σ
  let R := sqrt (2*σ/π)
  let C := 2*(sqrt (clipVar p 1))⁻¹*exp (-1)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hp1 : p<1 := by linarith only [hp']
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hmn : (m:ℝ)≤(n:ℝ)*p := Nat.floor_le (by positivity)
  have hk : k≤m+1 := by
    dsimp [k,m]
    apply Nat.add_le_add_right
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left
      (clipProb_le_mean hp hp1 (by norm_num)) hnR.le)
  have hkr : 0<k := by dsimp [k]; omega
  have hEnd : k+d=m+1 := by dsimp [d]; omega
  have hX0 : clipProb p 1<x 0 := by
    dsimp [x]
    rw [lt_div_iff₀ hnR,mul_comm (clipProb p 1)]
    dsimp [k]
    push_cast
    exact Nat.lt_floor_add_one _
  have hEq : outwardNearMass n p a =
      ∑ i ∈ Finset.range d, outwardFailureTerm n (k+i) p a := outwardNearMass_shift hn hp hp'
  by_cases h0 : d=0
  · simp [hEq,h0]
    norm_num
  have hkd : k≤m := by dsimp [d] at h0; omega
  have hStart : x 0≤p := by
    apply (div_le_iff₀ hnR).2
    rw [Nat.add_zero,mul_comm p]
    exact (by exact_mod_cast hkd : (k:ℝ)≤m).trans hmn
  have hFinish : p≤x d := by
    apply (le_div_iff₀ hnR).2
    rw [hEnd,mul_comm p]
    dsimp [m]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hx (i : ℕ) : x (i+1)-x i=1/(n:ℝ) := by dsimp [x]; push_cast; ring
  have hFnon : ∀ t, 0≤f t := nearDensity_nonneg hp hp1 hσ
  have hFc : Continuous f := nearDensity_continuous hp hp1 _
  have hCount : 2*sqrt a*outwardNearMass n p a ≤
      R*(∑ i ∈ Finset.range d, (1/(n:ℝ))*f (x i)) := by
    rw [hEq,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hid : i<d := Finset.mem_range.mp hi
    have hik : k+i≤m := by omega
    have hJ0 : 0<k+i := by omega
    have hJL : (k+i:ℕ)<n := by
      have hJ : (((k+i:ℕ):ℝ))≤(n:ℝ)*p := (by exact_mod_cast hik : (((k+i:ℕ):ℝ))≤m).trans hmn
      have hmP := mul_le_mul_of_nonneg_left hp' hnR.le
      have hN : (n:ℝ)*p<(n:ℝ) := by linarith only [hmP,hnR]
      exact_mod_cast hJ.trans_lt hN
    have hr0 : 0≤x i := by dsimp [x]; positivity
    have hxI : x i∈Icc (clipProb p 1) p := by
      refine ⟨hX0.le.trans ?_,?_⟩
      · apply div_le_div_of_nonneg_right _ hnR.le
        exact_mod_cast (show k+0≤k+i by omega)
      · apply (div_le_iff₀ hnR).2
        rw [mul_comm p]
        exact (by exact_mod_cast hik : (((k+i:ℕ):ℝ))≤m).trans hmn
    have hs := fitted_mass_stirling_scaled hJ0 hJL ha hnR
    rw [div_self hnR.ne',show (2:ℝ)*a*(n:ℝ)=2*σ by dsimp [σ]; ring] at hs
    have hW : (1/(n:ℝ))/sqrt (x i)*jacWeight 1 (x i)=(1/(n:ℝ))*nearWeight p (x i) := by
      unfold jacWeight nearWeight
      rw [one_mul,nearClamp_eq hxI,Real.sqrt_mul hr0,mul_inv]
      ring
    change 2*sqrt a*fittedMass n (k+i)≤R*((1/(n:ℝ))/sqrt (x i)*jacWeight 1 (x i)) at hs
    rw [hW] at hs
    have hK := nearKernel_nonneg hp hp1 hσ (x i)
    have hKF : kernel (σ*unitLowerKL p (x i))=nearKernel p σ (x i) := by
      unfold unitLowerKL nearKernel
      rw [min_eq_right hxI.2,nearClamp_eq hxI]
    have h := mul_le_mul_of_nonneg_right hs hK
    change 2*sqrt a*(fittedMass n (k+i)*kernel (σ*unitLowerKL p (x i))) ≤
      R*((1/(n:ℝ))*(nearKernel p σ (x i)*nearWeight p (x i)))
    rw [hKF]
    convert h using 1 <;> ring
  obtain ⟨V,hV,hDrop,hV0,hVC⟩ := nearDensity_drop_envelope hp hp' hσ
  have hMesh := unweighted_left_mesh (x:=x) d (by positivity : 0≤1/(n:ℝ)) hx hFc hV hDrop
  have hAfter : (∫ t in p..x d, f t)=0 := by
    calc
      _ = ∫ _t in p..x d, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hFinish] at ht
        exact nearDensity_zero_after_mean hp hp1 ht.1
      _ = 0 := by simp
  have hEqI : (∫ t in x 0..x d, f t)=∫ t in x 0..p, f t := by
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable (x 0) p) (hFc.intervalIntegrable p (x d)),hAfter,add_zero]
  have hI : (∫ t in x 0..p, f t)≤∫ t in clipProb p 1..p, f t :=
    intervalIntegral.integral_mono_interval hX0.le hStart le_rfl
      (Filter.Eventually.of_forall hFnon) (hFc.intervalIntegrable _ _)
  have hVC' : V (x d)-V (x 0)≤C := by
    have h := hVC (x d)
    change V (x d)≤C at h
    linarith only [h,hV0 (x 0)]
  have hAll := hCount.trans (mul_le_mul_of_nonneg_left hMesh (sqrt_nonneg _))
  rw [hEqI] at hAll
  apply hAll.trans
  calc
    _ ≤ R*((∫ t in clipProb p 1..p, f t)+(1/(n:ℝ))*C) :=
      mul_le_mul_of_nonneg_left (add_le_add hI
        (mul_le_mul_of_nonneg_left hVC' (by positivity))) (sqrt_nonneg _)
    _ = R*(∫ t in clipProb p 1..p, f t)+R*(1/(n:ℝ))*C := by ring
    _ ≤ _ := add_le_add (near_continuum_integral_bound hp hp1 hσ)
        (near_scaled_mesh_budget hn hp hp' ha ha' hB)

/-- Large normalized tilt, with a purely analytic near/far assembly. -/
theorem outward_high_tau_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (ha' : a≤1)
    (hB : 512≤(n:ℝ)*p) (hT : 60≤a*((n:ℝ)*p)) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1 := by
  rw [outward_failure_partition hn hp hp']
  apply (add_le_add (outward_far_counts_bound hn hp hp' ha hB hT)
    (outward_near_counts_bound hn hp hp' ha ha' hB)).trans
  apply (le_div_iff₀ (exp_pos _)).2
  linarith only [Real.exp_one_lt_d9]

/-- The complete outward high-intensity bound for every tilt a∈[0,1]. -/
theorem outward_high_intensity_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (ha' : a≤1) (hB : 512≤(n:ℝ)*p) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1 := by
  rcases le_total (a*((n:ℝ)*p)) 60 with h|h
  · exact outward_high_intensity_through_60 hn hp hp' ha hB h
  · exact outward_high_tau_sharp hn hp hp' ha ha' hB h

#print axioms outward_failure_partition
#print axioms outward_near_counts_bound
#print axioms outward_high_tau_sharp
#print axioms outward_high_intensity_sharp
end SharpKL
