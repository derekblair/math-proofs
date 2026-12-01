import SharpKLOutwardRightMesh

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

private theorem outwardNearMass_right_shift {n : ℕ} (hn : 0<n) {p a : ℝ}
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

theorem outward_near_right_transfer {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) :
    2*sqrt a*outwardNearMass n p a≤
      3/5 + sqrt (2*(a*(n:ℝ))/π)*(1/(n:ℝ))*
        ((sqrt (clipVar p 1))⁻¹*exp (-1)+nearDensity p (a*(n:ℝ)) (clipProb p 1)) := by
  let m := ⌊(n:ℝ)*p⌋₊
  let k := ⌊(n:ℝ)*clipProb p 1⌋₊+1
  let d := m+1-k
  let x := fun i : ℕ => ((⌊(n:ℝ)*clipProb p 1⌋₊+i:ℕ):ℝ)/(n:ℝ)
  let σ := a*(n:ℝ)
  let f := nearDensity p σ
  let R := sqrt (2*σ/π)
  let C := (sqrt (clipVar p 1))⁻¹*exp (-1)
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
  have hX0 : clipProb p 1<x 1 := by
    dsimp [x]
    rw [lt_div_iff₀ hnR,mul_comm (clipProb p 1)]
    push_cast
    exact Nat.lt_floor_add_one _
  have hEq : outwardNearMass n p a =
      ∑ i ∈ Finset.range d, outwardFailureTerm n (k+i) p a := outwardNearMass_right_shift hn hp hp'
  by_cases h0 : d=0
  · simp only [hEq,h0,Finset.range_zero,Finset.sum_empty,mul_zero]
    have hD := nearDensity_nonneg hp hp1 hσ (clipProb p 1)
    change 0≤3/5+R*(1/(n:ℝ))*(C+f (clipProb p 1))
    apply add_nonneg (by norm_num)
    exact mul_nonneg (by positivity) (add_nonneg (by positivity) hD)
  have hxd : (⌊(n:ℝ)*clipProb p 1⌋₊+d:ℕ)=m := by dsimp [k] at hEnd; omega
  have hStart : x 0≤clipProb p 1 := by
    apply (div_le_iff₀ hnR).2
    dsimp [x]
    rw [mul_comm (clipProb p 1)]
    exact Nat.floor_le (mul_nonneg hnR.le (clipProb_pos hp hp1 1).le)
  have hFinish : x d≤p := by
    apply (div_le_iff₀ hnR).2
    change ((⌊(n:ℝ)*clipProb p 1⌋₊+d:ℕ):ℝ)≤p*(n:ℝ)
    rw [hxd,mul_comm p]
    exact hmn
  have hCd : clipProb p 1≤x d := by
    apply hX0.le.trans
    apply div_le_div_of_nonneg_right _ hnR.le
    exact_mod_cast (show ⌊(n:ℝ)*clipProb p 1⌋₊+1≤⌊(n:ℝ)*clipProb p 1⌋₊+d by omega)
  have hx (i : ℕ) : x (i+1)-x i=1/(n:ℝ) := by dsimp [x]; push_cast; ring
  have hFnon : ∀ t, 0≤f t := nearDensity_nonneg hp hp1 hσ
  have hFc : Continuous f := nearDensity_continuous hp hp1 _
  have hCount : 2*sqrt a*outwardNearMass n p a ≤
      R*(∑ i ∈ Finset.range d, (1/(n:ℝ))*f (x (i+1))) := by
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
    have hXi : x (i+1)=((k+i:ℕ):ℝ)/(n:ℝ) := by
      dsimp [x,k]
      rw [show ⌊(n:ℝ)*clipProb p 1⌋₊+(i+1)=⌊(n:ℝ)*clipProb p 1⌋₊+1+i by omega]
    have hr0 : 0≤x (i+1) := by dsimp [x]; positivity
    have hxI : x (i+1)∈Icc (clipProb p 1) p := by
      rw [hXi]
      refine ⟨hX0.le.trans ?_,?_⟩
      · apply div_le_div_of_nonneg_right _ hnR.le
        dsimp [x,k]
        exact_mod_cast (show ⌊(n:ℝ)*clipProb p 1⌋₊+1≤⌊(n:ℝ)*clipProb p 1⌋₊+1+i by omega)
      · apply (div_le_iff₀ hnR).2
        rw [mul_comm p]
        exact (by exact_mod_cast hik : (((k+i:ℕ):ℝ))≤m).trans hmn
    have hs := fitted_mass_stirling_scaled hJ0 hJL ha hnR
    rw [div_self hnR.ne',show (2:ℝ)*a*(n:ℝ)=2*σ by dsimp [σ]; ring] at hs
    have hW : (1/(n:ℝ))/sqrt (x (i+1))*jacWeight 1 (x (i+1))=(1/(n:ℝ))*nearWeight p (x (i+1)) := by
      unfold jacWeight nearWeight
      rw [one_mul,nearClamp_eq hxI,Real.sqrt_mul hr0,mul_inv]
      ring
    rw [←hXi] at hs
    change 2*sqrt a*fittedMass n (k+i)≤R*((1/(n:ℝ))/sqrt (x (i+1))*jacWeight 1 (x (i+1))) at hs
    rw [hW] at hs
    have hK := nearKernel_nonneg hp hp1 hσ (x (i+1))
    have hKF : kernel (σ*unitLowerKL p (x (i+1)))=nearKernel p σ (x (i+1)) := by
      unfold unitLowerKL nearKernel
      rw [min_eq_right hxI.2,nearClamp_eq hxI]
    have h := mul_le_mul_of_nonneg_right hs hK
    unfold outwardFailureTerm
    rw [←hXi]
    change 2*sqrt a*(fittedMass n (k+i)*kernel (σ*unitLowerKL p (x (i+1)))) ≤
      R*((1/(n:ℝ))*(nearKernel p σ (x (i+1))*nearWeight p (x (i+1))))
    rw [hKF]
    convert h using 1 <;> ring
  obtain ⟨V,hV,hRise,hV0,hVC⟩ := outward_near_rise_envelope hp hp' hσ
  have hMesh := unweighted_right_mesh (x:=x) d (by positivity : 0≤1/(n:ℝ)) hx hFc hV hRise
  have hI₀ : (∫ t in x 0..clipProb p 1, f t)=
      (clipProb p 1-x 0)*f (clipProb p 1) := by
    calc
      _ = ∫ _t in x 0..clipProb p 1, f (clipProb p 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hStart] at ht
        have hc (r : ℝ) (hr : r≤clipProb p 1) : nearClamp p r=clipProb p 1 := by
          unfold nearClamp
          rw [max_eq_left hr,min_eq_right (clipProb_le_mean hp hp1 (by norm_num))]
        dsimp [f,nearDensity,nearKernel,nearWeight]
        rw [hc t ht.2,hc _ le_rfl]
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]
  have hI₁ : (∫ t in clipProb p 1..x d,f t)≤∫ t in clipProb p 1..p,f t :=
    intervalIntegral.integral_mono_interval le_rfl hCd hFinish
      (Filter.Eventually.of_forall hFnon) (hFc.intervalIntegrable _ _)
  have hE : clipProb p 1-x 0≤1/(n:ℝ) := by
    have hh := hx 0
    change x 1-x 0=1/(n:ℝ) at hh
    linarith only [hX0,hh]
  have hI : (∫ t in x 0..x d, f t)≤
      (∫ t in clipProb p 1..p, f t)+(1/(n:ℝ))*f (clipProb p 1) := by
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable (x 0) (clipProb p 1))
      (hFc.intervalIntegrable (clipProb p 1) (x d)),hI₀]
    linarith only [hI₁,mul_le_mul_of_nonneg_right hE (hFnon (clipProb p 1))]
  have hVC' : V (x d)-V (x 0)≤C := by
    have h := hVC (x d)
    change V (x d)≤C at h
    linarith only [h,hV0 (x 0)]
  have hAll := hCount.trans (mul_le_mul_of_nonneg_left hMesh (sqrt_nonneg _))
  have hJ := near_continuum_integral_bound hp hp1 hσ
  change R*(∫ t in clipProb p 1..p, f t)≤3/5 at hJ
  have hCombined : (∫ t in x 0..x d, f t)+(1/(n:ℝ))*(V (x d)-V (x 0))≤
      (∫ t in clipProb p 1..p, f t)+(1/(n:ℝ))*(C+f (clipProb p 1)) := by
    linarith only [hI,mul_le_mul_of_nonneg_left hVC' (by positivity : 0≤1/(n:ℝ))]
  have hR := hAll.trans (mul_le_mul_of_nonneg_left hCombined (sqrt_nonneg _))
  change _ ≤ 3/5+R*(1/(n:ℝ))*(C+f (clipProb p 1))
  linarith only [hR,hJ]

#print axioms outward_near_right_transfer
end SharpKL
