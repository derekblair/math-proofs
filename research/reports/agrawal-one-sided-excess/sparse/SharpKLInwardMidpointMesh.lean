import SharpKLInwardNearCounts
namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

/-- In the reflected midpoint clip the inverse variance is globally
nondecreasing after clamping, so it contributes no downward variation. -/
theorem nearDensityT_midpoint_drop {p T σ v : ℝ} (hp : 1/2≤p) (hp' : p<1) (hT : 0≤T)
    (hσ : 0≤σ) (hv : 0<v) (hClip : clipProb p T=1/2)
    (hmin : ∀ r∈Icc (clipProb p T) p, v≤r*(1-r)) :
    ∃ V : ℝ → ℝ, Monotone V ∧
      (∀ x y : ℝ, x≤y → nearDensityT p T σ x-nearDensityT p T σ y≤V y-V x) ∧
      (∀ x, 0≤V x) ∧ (∀ x, V x≤(sqrt v)⁻¹*exp (-1)) := by
  have hp0 : 0<p := by linarith only [hp]
  have hG0 := nearKernelT_nonneg hp0 hp' hT hσ
  have hGC (x : ℝ) : nearKernelT p T σ x≤exp (-1) := kernel_peak _
  have hH0 := nearWeightT_nonneg p T
  have hHC := nearWeightT_bound hp0 hp' hT hv hmin
  obtain ⟨c,hU,hD⟩ := nearKernelT_unimodal hp0 hp' hT hσ
  obtain ⟨G,hG,hGd,hG0',hGC'⟩ := peak_drop_envelope hU hD hG0 hGC
  have hM : Monotone (nearWeightT p T) := by
    intro x y hxy
    have hx := nearClampT_mem hp0 hp' hT x
    have hy := nearClampT_mem hp0 hp' hT y
    have hL : 1/2≤nearClampT p T x := by simpa only [hClip] using hx.1
    have hxy' := nearClampT_mono p T hxy
    have hS : 0≤nearClampT p T x+nearClampT p T y-1 := by linarith only [hL,hxy']
    have hP : nearClampT p T y*(1-nearClampT p T y)≤
        nearClampT p T x*(1-nearClampT p T x) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy') hS]
    unfold nearWeightT
    apply inv_anti₀ (sqrt_pos.mpr (mul_pos _ _)) (sqrt_le_sqrt hP)
    · linarith only [hL,hxy']
    · linarith only [hy.2,hp']
  refine ⟨fun x => (sqrt v)⁻¹*G x, fun x y hxy =>
    mul_le_mul_of_nonneg_left (hG hxy) (by positivity), ?_, ?_, ?_⟩
  · intro x y hxy
    unfold nearDensityT
    have hA := mul_le_mul_of_nonneg_left (hM hxy) (hG0 y)
    have hB := mul_le_mul_of_nonneg_right (hHC x) (sub_nonneg.mpr (hG hxy))
    have hD' := mul_le_mul_of_nonneg_right (hGd x y hxy) (hH0 x)
    nlinarith only [hA,hB,hD']
  · intro x
    exact mul_nonneg (by positivity) (hG0' x)
  · intro x
    exact mul_le_mul_of_nonneg_left (hGC' x) (by positivity)

theorem inward_reflected_midpoint_transfer {n : ℕ} (hn : 0<n) {p a T v : ℝ}
    (hp : 1/2≤p) (hp' : p<1) (ha : 0≤a) (hT : 0≤T) (hv : 0<v)
    (hClip : clipProb p T=1/2) (hmin : ∀ r∈Icc (clipProb p T) p, v≤r*(1-r)) :
    2*sqrt a*inwardReflectedNearMass n p a T ≤
      sqrt (2*(a*(n:ℝ))/π)*(∫ r in clipProb p T..p, nearDensityT p T (a*(n:ℝ)) r)+
      sqrt (2*(a*(n:ℝ))/π)*(1/(n:ℝ))*((sqrt v)⁻¹*exp (-1)) := by
  let m := ⌊(n:ℝ)*p⌋₊
  let k := ⌊(n:ℝ)*clipProb p T⌋₊+1
  let d := m+1-k
  let x := fun i : ℕ => ((k+i:ℕ):ℝ)/(n:ℝ)
  let σ := a*(n:ℝ)
  let f := nearDensityT p T σ
  let R := sqrt (2*σ/π)
  let C := (sqrt (v))⁻¹*exp (-1)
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
  obtain ⟨V,hV,hDrop,hV0,hVC⟩ := nearDensityT_midpoint_drop hp hp1 hT hσ hv hClip hmin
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



#print axioms inward_reflected_midpoint_transfer
end SharpKL
