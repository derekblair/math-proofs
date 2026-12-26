import SharpKLUniformMesh
import SharpKLOutwardBase

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

noncomputable def tailKernel (z : ℝ) : ℝ :=
  if 1≤z then kernel z else exp (-1)

theorem kernel_le_tailKernel {u z : ℝ} (h : z≤u) : kernel u≤tailKernel z := by
  unfold tailKernel
  split
  · rename_i hz
    exact kernel_anti hz (hz.trans h) h
  · exact kernel_peak _

noncomputable def outwardZ (p σ y : ℝ) : ℝ := σ*unitLowerKL p (p*y)

noncomputable def outwardG (p σ y : ℝ) : ℝ := kernel (outwardZ p σ y)

private theorem outwardZ_anti {p σ : ℝ} (hp : 0<p) (hp' : p<1) (hσ : 0≤σ) :
    AntitoneOn (outwardZ p σ) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hMem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : p*t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hp.le ht.1,
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hp.le : p*t≤p).trans hp'.le⟩
  exact mul_le_mul_of_nonneg_left ((unitLowerKL_anti hp hp') (hMem x hx) (hMem y hy)
    (mul_le_mul_of_nonneg_left hxy hp.le)) hσ

private theorem outwardZ_cont (p σ : ℝ) : Continuous (outwardZ p σ) := by
  unfold outwardZ
  exact continuous_const.mul ((unitLowerKL_continuous p).comp (continuous_const.mul continuous_id))

private theorem outwardG_cont (p σ : ℝ) : Continuous (outwardG p σ) := by
  have hc : Continuous kernel := by unfold kernel; fun_prop
  exact hc.comp (outwardZ_cont p σ)

private theorem outwardG_nonneg {p σ y : ℝ} (hp : 0<p) (hp' : p<1) (hσ : 0≤σ)
    (hy : y ∈ Icc (0:ℝ) 1) : 0≤outwardG p σ y := by
  have hR : min p (p*y) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min hp.le (mul_nonneg hp.le hy.1),(min_le_left _ _).trans hp'.le⟩
  have hZ := mul_nonneg hσ (unitKL_nonneg hp hp' hR)
  unfold outwardG kernel outwardZ unitLowerKL
  exact mul_nonneg hZ (exp_pos _).le

private theorem outward_gated_reflect {n j : ℕ} (hn : 0<n) (hj : j≤n)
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

private theorem outward_prefix {n : ℕ} (hn : 0<n) {p a : ℝ} (hp : 0<p) (hp' : p≤1/2) :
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
    rw [fitted_mass_reflect hjn,outward_gated_reflect hn hjn hp]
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

/-- Exact high-intensity analytic transfer on the outward branch. The two
terms in the minimum are the verified global and split lattice errors.
The remaining inputs to a sharp numerical bound are continuum integrals
and scalar parameters, not the original binomial sum. -/
theorem outward_lattice_to_continuum {n : ℕ} (hn : 0<n) {p a Y : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (hY : Y ∈ Icc (0:ℝ) 1) (hYp : 0<Y) :
    let B := (n:ℝ)*p
    let σ := a*(n:ℝ)
    let g := outwardG p σ
    let h := jacWeight p
    let C := exp (-1:ℝ)
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤
      2*sqrt a*tailKernel (outwardZ p σ 0) +
      sqrt (2*a*B/π) * (2*(∫ t in (0:ℝ)..1, g (t^2)*h (t^2)) +
        min ((2*sqrt (1/B))*((2*h 1-1)*C))
          ((2*sqrt (1/B))*((2*h Y-1)*tailKernel (outwardZ p σ Y))+
            (2*(1/B)/sqrt Y)*((2*h 1-1)*C))) := by
  dsimp only
  let B := (n:ℝ)*p
  let σ := a*(n:ℝ)
  let g := outwardG p σ
  let h := jacWeight p
  let m := ⌊B⌋₊
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hB : 0<B := by dsimp [B]; positivity
  have hm : (m:ℝ)≤B := Nat.floor_le hB.le
  have hBn : B<(n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hp' hnR.le
    dsimp [B]
    linarith only [hh,hnR]
  have hp1 : p<1 := by linarith only [hp']
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hZa := outwardZ_anti hp hp1 hσ
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  obtain ⟨c,hc,hUp,hDn⟩ := kernel_of_anti_unimodal (outwardZ_cont p σ) hZa
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0≤g t := outwardG_nonneg hp hp1 hσ ht
  have hC₀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) Y) : g t≤tailKernel (outwardZ p σ Y) :=
    kernel_le_tailKernel (hZa ⟨ht.1,ht.2.trans hY.2⟩ hY ht.2)
  have hQ := uniform_mesh_bound m hB hm hc hY hYp (outwardG_cont p σ).continuousOn
    (jacWeight_continuousOn hp.le hp1) hUp hDn (jacWeight_mono hp.le hp1)
    (by rw [jacWeight_zero]) hg hC₀ (fun t _ => kernel_peak (outwardZ p σ t))
  have hRho : B/(n:ℝ)=p := by dsimp [B]; field_simp [hnR.ne']
  have hSum :
      2*sqrt a*(∑ j ∈ Finset.range m, fittedMass n (j+1)*g (((j+1:ℕ):ℝ)/B)) ≤
        sqrt (2*a*B/π)*(∑ j ∈ Finset.range m, (1/B)/sqrt (((j+1:ℕ):ℝ)/B)*
          (g (((j+1:ℕ):ℝ)/B)*h (((j+1:ℕ):ℝ)/B))) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjm : j+1≤m := Finset.mem_range.mp hj
    have hjB : (((j+1:ℕ):ℝ))≤B := (by exact_mod_cast hjm : (((j+1:ℕ):ℝ))≤m).trans hm
    have hjn : j+1<n := by exact_mod_cast hjB.trans_lt hBn
    have hy : (((j+1:ℕ):ℝ)/B) ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hB).2 hjB⟩
    have hs := fitted_mass_stirling_scaled (n:=n) (k:=j+1) (by omega) hjn ha hB
    rw [hRho] at hs
    have ht := mul_le_mul_of_nonneg_right hs (hg _ hy)
    convert ht using 1 <;> (try dsimp [h]); all_goals ring
  rw [outward_prefix hn hp hp',mul_add]
  have hAtom := mul_le_mul_of_nonneg_left
    (kernel_le_tailKernel (le_rfl : outwardZ p σ 0≤outwardZ p σ 0)) (by positivity : 0≤2*sqrt a)
  exact add_le_add hAtom (hSum.trans (mul_le_mul_of_nonneg_left hQ (by positivity)))

#print axioms outward_lattice_to_continuum
end SharpKL
