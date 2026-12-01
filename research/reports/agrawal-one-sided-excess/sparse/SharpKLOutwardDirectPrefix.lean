import SharpKLOutwardDirectBand

namespace SharpKL
open Real Set
open scoped BigOperators

private theorem outward_direct_gated_reflect {n j : ℕ} (hn : 0<n) (hj : j≤n)
    {p a : ℝ} (hp : 0<p) :
    gatedKernel n (n-j) (1-p) a = outwardG p (a*(n:ℝ)) ((j:ℝ)/((n:ℝ)*p)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hs : p*((j:ℝ)/((n:ℝ)*p))=(j:ℝ)/(n:ℝ) := by field_simp [hp.ne',hnR.ne']
  have hR : ((n-j:ℕ):ℝ)/(n:ℝ)=1-(j:ℝ)/(n:ℝ) := by
    rw [Nat.cast_sub hj]
    field_simp [hnR.ne']
  rw [gatedKernel_to_continuum hn (Nat.sub_le _ _),hR]
  unfold outwardG outwardZ
  rw [hs,unitLowerKL_reflect]

theorem outward_direct_prefix {n : ℕ} (hn : 0<n) {p a : ℝ} (hp : 0<p) (hp' : p≤1/2) :
    let B := (n:ℝ)*p
    let m := ⌊B⌋₊
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) =
      2*sqrt a*(outwardG p (a*(n:ℝ)) 0 +
        ∑ j ∈ Finset.range m, fittedMass n (j+1)*outwardG p (a*(n:ℝ)) (((j+1:ℕ):ℝ)/B)) := by
  dsimp only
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
  have hp01 : 0<1-p := by linarith only [hp']
  have hp10 : 1-p<1 := by linarith only [hp]
  rw [(signedMoment_hasDerivAt n (1-p) (1-a)).deriv,original_to_fitted hn hp01 hp10]
  have hR : (∑ k ∈ Finset.range (n+1), fittedMass n k*gatedKernel n k (1-p) a) =
      ∑ j ∈ Finset.range (n+1), fittedMass n j*outwardG p (a*(n:ℝ)) ((j:ℝ)/B) := by
    rw [←Finset.sum_range_reflect (fun k => fittedMass n k*gatedKernel n k (1-p) a) (n+1)]
    simp only [Nat.add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [fitted_mass_reflect hjn,outward_direct_gated_reflect hn hjn hp]
  rw [hR]
  have hCut : (∑ j ∈ Finset.range (n+1), fittedMass n j*outwardG p (a*(n:ℝ)) ((j:ℝ)/B)) =
      ∑ j ∈ Finset.range (m+1), fittedMass n j*outwardG p (a*(n:ℝ)) ((j:ℝ)/B) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hj'
    have hjm : m<j := by
      have hh := Finset.mem_range.mp hj
      by_contra hx
      exact hj' (Finset.mem_range.mpr (by omega))
    have hJ : B<(j:ℝ) := (Nat.floor_lt hB.le).mp hjm
    have hJ' : p≤p*((j:ℝ)/B) := by
      have h1 : (1:ℝ)≤(j:ℝ)/B := (le_div_iff₀ hB).2 (by simpa using hJ.le)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hp.le
    have hZ : outwardG p (a*(n:ℝ)) ((j:ℝ)/B)=0 := by
      unfold outwardG outwardZ unitLowerKL
      rw [min_eq_left hJ',unitKL_at_mean,mul_zero]
      simp [kernel]
    rw [hZ,mul_zero]
  rw [hCut,Finset.sum_range_succ']
  have hFit : fittedMass n 0=1 := by simp [fittedMass,hnR.ne']
  simp only [hFit,one_mul,Nat.cast_zero,zero_div]
  congr 1
  ring


#print axioms outward_direct_prefix

theorem outward_direct_prefix_full {n : ℕ} (hn : 0<n) {p a : ℝ} (hp : 0<p) (hp' : p≤1/2) :
    let q := (n:ℝ)*p
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) =
      2*sqrt a*(∑ k ∈ Finset.range (⌊q⌋₊+1),
         fittedMass n k*kernel (a*q*outwardShapeClosed p ((k:ℝ)/q))) := by
  dsimp only
  let q := (n:ℝ)*p
  have hNr : (0:ℝ)<n := by exact_mod_cast hn
  have hq : 0<q := by dsimp [q]; positivity
  have hp₁ : p<1 := by linarith only [hp']
  have hs : a*q/p=a*(n:ℝ) := by dsimp [q]; field_simp [hp.ne']
  have e (j : ℕ) (hj : (j:ℝ)≤q) :
      outwardG p (a*(n:ℝ)) ((j:ℝ)/q)=kernel (a*q*outwardShapeClosed p ((j:ℝ)/q)) := by
    rw [←hs]
    exact outward_shape_for_count hp hp₁ hq hj
  rw [outward_direct_prefix hn hp hp', Finset.sum_range_succ']
  have h0 : fittedMass n 0=1 := by simp [fittedMass,hNr.ne']
  simp only [h0,one_mul,Nat.cast_zero,zero_div]
  have e0 : outwardG p (a*(n:ℝ)) 0=kernel (a*q*outwardShapeClosed p 0) := by
    have hh : ((0:ℕ):ℝ)≤q := by simpa only [Nat.cast_zero] using hq.le
    simpa only [Nat.cast_zero,zero_div] using e 0 hh
  rw [e0,add_comm (kernel (a*q*outwardShapeClosed p 0))]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  have hm := Nat.floor_le hq.le
  have hj' : (j+1:ℕ)≤⌊q⌋₊ := by
      have h := Finset.mem_range.mp hj
      change j<⌊q⌋₊ at h
      omega
  rw [e _ ((by exact_mod_cast hj' : ((j+1:ℕ):ℝ)≤⌊q⌋₊).trans hm)]

#print axioms outward_direct_prefix_full
end SharpKL
