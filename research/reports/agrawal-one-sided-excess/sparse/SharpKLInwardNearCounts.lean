import SharpKLInwardNearVariation

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

noncomputable def inwardReflectedNearTerm (n j : ℕ) (p a : ℝ) : ℝ :=
  fittedMass n j*kernel ((a*(n:ℝ))*unitLowerKL p ((j:ℝ)/(n:ℝ)))

noncomputable def inwardReflectedNearMass (n : ℕ) (p a T : ℝ) : ℝ :=
  let k := ⌊(n:ℝ)*clipProb p T⌋₊+1
  let m := ⌊(n:ℝ)*p⌋₊
  ∑ i ∈ Finset.range (m+1-k), inwardReflectedNearTerm n (k+i) p a

theorem inward_reflected_near_transfer {n : ℕ} (hn : 0<n) {p a T v : ℝ}
    (hp : 1/2≤p) (hp' : p<1) (ha : 0≤a) (hT : 0≤T) (hv : 0<v)
    (hmin : ∀ r∈Icc (clipProb p T) p, v≤r*(1-r)) :
    2*sqrt a*inwardReflectedNearMass n p a T ≤
      sqrt (2*(a*(n:ℝ))/π)*(∫ r in clipProb p T..p, nearDensityT p T (a*(n:ℝ)) r)+
      sqrt (2*(a*(n:ℝ))/π)*(1/(n:ℝ))*(2*(sqrt v)⁻¹*exp (-1)) := by
  let m := ⌊(n:ℝ)*p⌋₊
  let k := ⌊(n:ℝ)*clipProb p T⌋₊+1
  let d := m+1-k
  let x := fun i : ℕ => ((k+i:ℕ):ℝ)/(n:ℝ)
  let σ := a*(n:ℝ)
  let f := nearDensityT p T σ
  let R := sqrt (2*σ/π)
  let C := 2*(sqrt (v))⁻¹*exp (-1)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hp0 : 0<p := by linarith only [hp]
  have hp1 : p<1 := hp'
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hmn : (m:ℝ)≤(n:ℝ)*p := Nat.floor_le (by positivity)
  have hk : k≤m+1 := by
    dsimp [k,m]
    apply Nat.add_le_add_right
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left
      (clipProb_le_mean hp0 hp1 hT) hnR.le)
  have hkr : 0<k := by dsimp [k]; omega
  have hEnd : k+d=m+1 := by dsimp [d]; omega
  have hX0 : clipProb p T<x 0 := by
    dsimp [x]
    rw [lt_div_iff₀ hnR,mul_comm (clipProb p T)]
    dsimp [k]
    push_cast
    exact Nat.lt_floor_add_one _
  have hEq : inwardReflectedNearMass n p a T =
      ∑ i ∈ Finset.range d, inwardReflectedNearTerm n (k+i) p a := rfl
  by_cases h0 : d=0
  · rw [hEq,h0]
    simp only [Finset.range_zero,Finset.sum_empty,mul_zero]
    have hI : 0≤∫ r in clipProb p T..p, nearDensityT p T (a*(n:ℝ)) r :=
      intervalIntegral.integral_nonneg (clipProb_le_mean hp0 hp1 hT)
        (fun r _ => nearDensityT_nonneg hp0 hp1 hT hσ r)
    exact add_nonneg (mul_nonneg (sqrt_nonneg _) hI) (by positivity)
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
  have hFnon : ∀ t, 0≤f t := nearDensityT_nonneg hp0 hp1 hT hσ
  have hFc : Continuous f := nearDensityT_continuous hp0 hp1 hT _
  have hCount : 2*sqrt a*inwardReflectedNearMass n p a T ≤
      R*(∑ i ∈ Finset.range d, (1/(n:ℝ))*f (x i)) := by
    rw [hEq,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hid : i<d := Finset.mem_range.mp hi
    have hik : k+i≤m := by omega
    have hJ0 : 0<k+i := by omega
    have hJL : (k+i:ℕ)<n := by
      have hJ : (((k+i:ℕ):ℝ))≤(n:ℝ)*p := (by exact_mod_cast hik : (((k+i:ℕ):ℝ))≤m).trans hmn
      have hN : (n:ℝ)*p<(n:ℝ) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hp1 hnR
      exact_mod_cast hJ.trans_lt hN
    have hr0 : 0≤x i := by dsimp [x]; positivity
    have hxI : x i∈Icc (clipProb p T) p := by
      refine ⟨hX0.le.trans ?_,?_⟩
      · apply div_le_div_of_nonneg_right _ hnR.le
        exact_mod_cast (show k+0≤k+i by omega)
      · apply (div_le_iff₀ hnR).2
        rw [mul_comm p]
        exact (by exact_mod_cast hik : (((k+i:ℕ):ℝ))≤m).trans hmn
    have hs := fitted_mass_stirling_scaled hJ0 hJL ha hnR
    rw [div_self hnR.ne',show (2:ℝ)*a*(n:ℝ)=2*σ by dsimp [σ]; ring] at hs
    have hW : (1/(n:ℝ))/sqrt (x i)*jacWeight 1 (x i)=(1/(n:ℝ))*nearWeightT p T (x i) := by
      unfold jacWeight nearWeightT
      rw [one_mul,nearClampT_eq hxI,Real.sqrt_mul hr0,mul_inv]
      ring
    change 2*sqrt a*fittedMass n (k+i)≤R*((1/(n:ℝ))/sqrt (x i)*jacWeight 1 (x i)) at hs
    rw [hW] at hs
    have hK := nearKernelT_nonneg hp0 hp1 hT hσ (x i)
    have hKF : kernel (σ*unitLowerKL p (x i))=nearKernelT p T σ (x i) := by
      unfold unitLowerKL nearKernelT
      rw [min_eq_right hxI.2,nearClampT_eq hxI]
    have h := mul_le_mul_of_nonneg_right hs hK
    change 2*sqrt a*(fittedMass n (k+i)*kernel (σ*unitLowerKL p (x i))) ≤
      R*((1/(n:ℝ))*(nearKernelT p T σ (x i)*nearWeightT p T (x i)))
    rw [hKF]
    convert h using 1 <;> ring
  obtain ⟨V,hV,hDrop,hV0,hVC⟩ := nearDensityT_drop hp hp1 hT hσ hv hmin
  have hMesh := unweighted_left_mesh (x:=x) d (by positivity : 0≤1/(n:ℝ)) hx hFc hV hDrop
  have hAfter : (∫ t in p..x d, f t)=0 := by
    calc
      _ = ∫ _t in p..x d, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hFinish] at ht
        exact nearDensityT_zero_after_mean hp0 hp1 hT ht.1
      _ = 0 := by simp
  have hEqI : (∫ t in x 0..x d, f t)=∫ t in x 0..p, f t := by
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable (x 0) p) (hFc.intervalIntegrable p (x d)),hAfter,add_zero]
  have hI : (∫ t in x 0..p, f t)≤∫ t in clipProb p T..p, f t :=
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
    _ ≤ R*((∫ t in clipProb p T..p, f t)+(1/(n:ℝ))*C) :=
      mul_le_mul_of_nonneg_left (add_le_add hI
        (mul_le_mul_of_nonneg_left hVC' (by positivity))) (sqrt_nonneg _)
    _ = R*(∫ t in clipProb p T..p, f t)+R*(1/(n:ℝ))*C := by ring
    _ = _ := rfl


#print axioms inward_reflected_near_transfer
end SharpKL

