import SharpKLInwardNearClamp

namespace SharpKL
open Real Set

theorem nearClampT_mono (p T : ℝ) : Monotone (nearClampT p T) := by
  intro x y hxy
  exact min_le_min le_rfl (max_le_max le_rfl hxy)

private theorem nearClampT_before_clip {p T r : ℝ} (hp : 0<p) (hp' : p<1) (hT : 0≤T)
    (hr : r≤clipProb p T) : nearClampT p T r=clipProb p T := by
  unfold nearClampT
  rw [max_eq_left hr,min_eq_right (clipProb_le_mean hp hp' hT)]

theorem nearKernelT_unimodal {p T σ : ℝ} (hp : 0<p) (hp' : p<1) (hT : 0≤T) (hσ : 0≤σ) :
    ∃ c : ℝ, MonotoneOn (nearKernelT p T σ) (Iic c) ∧ AntitoneOn (nearKernelT p T σ) (Ici c) := by
  let r := clipProb p T
  let z : ℝ → ℝ := fun x => σ*unitKL p (nearClampT p T x)
  have hrp : r≤p := clipProb_le_mean hp hp' hT
  have hzC : Continuous z := continuous_const.mul ((unitKL_continuous p).comp (nearClampT_continuous p T))
  have hz : Antitone z := by
    intro x y hxy
    have hx := nearClampT_mem hp hp' hT x
    have hy := nearClampT_mem hp hp' hT y
    exact mul_le_mul_of_nonneg_left ((unitKL_antitone hp hp')
      ⟨(clipProb_pos hp hp' T).le.trans hx.1,hx.2⟩
      ⟨(clipProb_pos hp hp' T).le.trans hy.1,hy.2⟩ (nearClampT_mono p T hxy)) hσ
  have hzp : z p=0 := by
    dsimp [z]
    rw [nearClampT_eq ⟨hrp,le_rfl⟩,unitKL_at_mean,mul_zero]
  by_cases hz1 : z r≤1
  · refine ⟨r,?_,?_⟩
    · intro x hx y hy _
      change kernel (z x)≤kernel (z y)
      dsimp [z]
      rw [nearClampT_before_clip hp hp' hT hx,nearClampT_before_clip hp hp' hT hy]
    · intro x hx y hy hxy
      exact kernel_mono ((hz hy).trans hz1) ((hz hx).trans hz1) (hz hxy)
  have hMem : (1:ℝ)∈Icc (z p) (z r) := by
    rw [hzp]
    exact ⟨by norm_num,le_of_not_ge hz1⟩
  obtain ⟨c,_,hc⟩ := intermediate_value_Icc' hrp hzC.continuousOn hMem
  refine ⟨c,?_,?_⟩
  · intro x hx y hy hxy
    exact kernel_anti (hc.ge.trans (hz hy)) (hc.ge.trans (hz hx)) (hz hxy)
  · intro x hx y hy hxy
    exact kernel_mono ((hz hy).trans hc.le) ((hz hx).trans hc.le) (hz hxy)


theorem nearWeightT_valley {p T : ℝ} (hp : 1/2≤p) (hp' : p<1) (hT : 0≤T) :
    AntitoneOn (nearWeightT p T) (Iic (1/2)) ∧
    MonotoneOn (nearWeightT p T) (Ici (1/2)) := by
  have hp0 : 0<p := by linarith only [hp]
  have hA (r : ℝ) : 0<nearClampT p T r ∧ nearClampT p T r<1 :=
    ⟨(clipProb_pos hp0 hp' T).trans_le (nearClampT_mem hp0 hp' hT r).1,
       (nearClampT_mem hp0 hp' hT r).2.trans_lt hp'⟩
  constructor
  · intro x hx y hy hxy
    have hxy' := nearClampT_mono p T hxy
    have hh₀ : y≤1/2 := hy
    by_cases hC : clipProb p T≤1/2
    · have hx': x≤1/2 := hx
      have hxC : nearClampT p T x≤1/2 := (min_le_right _ _).trans (max_le hC hx')
      have hyC : nearClampT p T y≤1/2 := (min_le_right _ _).trans (max_le hC hh₀)
      have hSum : 0≤1-nearClampT p T x-nearClampT p T y := by linarith only [hxC,hyC]
      have hProd : nearClampT p T x*(1-nearClampT p T x)≤
          nearClampT p T y*(1-nearClampT p T y) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hxy') hSum]
      unfold nearWeightT
      exact inv_anti₀ (sqrt_pos.mpr (mul_pos (hA x).1 (sub_pos.mpr (hA x).2)))
        (sqrt_le_sqrt hProd)
    · have hle : y≤clipProb p T := hh₀.trans (le_of_not_ge hC)
      unfold nearWeightT
      rw [nearClampT_before_clip hp0 hp' hT (hxy.trans hle),nearClampT_before_clip hp0 hp' hT hle]
  · intro x hx y hy hxy
    have hxy' := nearClampT_mono p T hxy
    have hh₀ : 1/2≤x := hx
    have hxC : 1/2≤nearClampT p T x := le_min hp (hh₀.trans (le_max_right _ _))
    have hyC : 1/2≤nearClampT p T y := hxC.trans hxy'
    have hSum : 0≤nearClampT p T x+nearClampT p T y-1 := by linarith only [hxC,hyC]
    have hProd : nearClampT p T y*(1-nearClampT p T y)≤
        nearClampT p T x*(1-nearClampT p T x) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy') hSum]
    unfold nearWeightT
    exact inv_anti₀ (sqrt_pos.mpr (mul_pos (hA y).1 (sub_pos.mpr (hA y).2)))
      (sqrt_le_sqrt hProd)

theorem nearWeightT_bound {p T v : ℝ} (hp : 0<p) (hp' : p<1) (hT : 0≤T) (hv : 0<v)
    (hmin : ∀ r∈Icc (clipProb p T) p, v≤r*(1-r)) (x : ℝ) :
    nearWeightT p T x≤(sqrt v)⁻¹ := by
  unfold nearWeightT
  exact inv_anti₀ (sqrt_pos.2 hv) (sqrt_le_sqrt (hmin _ (nearClampT_mem hp hp' hT x)))

theorem nearDensityT_drop {p T σ v : ℝ} (hp : 1/2≤p) (hp' : p<1) (hT : 0≤T)
    (hσ : 0≤σ) (hv : 0<v) (hmin : ∀ r∈Icc (clipProb p T) p, v≤r*(1-r)) :
    ∃ V : ℝ → ℝ, Monotone V ∧
      (∀ x y : ℝ, x≤y → nearDensityT p T σ x-nearDensityT p T σ y≤V y-V x) ∧
      (∀ x, 0≤V x) ∧ (∀ x, V x≤2*(sqrt v)⁻¹*exp (-1)) := by
  have hp0 : 0<p := by linarith only [hp]
  have hG0 := nearKernelT_nonneg hp0 hp' hT hσ
  have hGC (x : ℝ) : nearKernelT p T σ x≤exp (-1) := kernel_peak _
  have hH0 := nearWeightT_nonneg p T
  have hHC := nearWeightT_bound hp0 hp' hT hv hmin
  obtain ⟨c,hU,hD⟩ := nearKernelT_unimodal hp0 hp' hT hσ
  obtain ⟨G,hG,hGd,hG0',hGC'⟩ := peak_drop_envelope hU hD hG0 hGC
  have ⟨hWl,hWr⟩ := nearWeightT_valley hp hp' hT
  obtain ⟨H,hH,hHd,hH0',hHC'⟩ := valley_drop_envelope hWl hWr hH0 hHC
  obtain ⟨V,hV,hVd,hV0,hVC⟩ := combined_drop_envelope
    (fun x => ⟨hG0 x,hGC x⟩) (fun x => ⟨hH0 x,hHC x⟩) hG hH
    (fun x => ⟨hG0' x,hGC' x⟩) (fun x => ⟨hH0' x,hHC' x⟩) hGd hHd
  refine ⟨V,hV,hVd,hV0,?_⟩
  intro x
  apply (hVC x).trans_eq
  ring

theorem variance_between_endpoints {l u x v : ℝ} (hx : x∈Icc l u)
    (hl : v≤l*(1-l)) (hu : v≤u*(1-u)) : v≤x*(1-x) := by
  by_cases h : x≤1/2
  · have hA : 0≤1-l-x := by linarith only [hx.1,h]
    exact hl.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) hA])
  · have hh : 1/2≤x := le_of_not_ge h
    have hA : 0≤x+u-1 := by linarith only [hx.2,hh]
    exact hu.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) hA])

theorem inward_near_variance_lower {p T r : ℝ} (hp : 0<p) (hp' : p≤1/2)
    (hr : r∈Icc (clipProb (1-p) T) (1-p))
    (hcut : (p/2)*exp (-1)≤clipVar (1-p) T) :
    (p/2)*exp (-1)≤r*(1-r) := by
  have hE : exp (-1:ℝ)≤1 := exp_le_one_iff.mpr (by norm_num)
  have hB : p/2≤(1-p)*p := by
    have h := mul_le_mul_of_nonneg_right (show 1/2≤1-p by linarith only [hp']) hp.le
    linarith only [h]
  apply variance_between_endpoints hr hcut
  rw [show 1-(1-p)=p by ring]
  have h := mul_le_mul_of_nonneg_left hE (show 0≤p/2 by positivity)
  exact h.trans (by simpa only [mul_one] using hB)

#print axioms inward_near_variance_lower
#print axioms nearDensityT_drop
end SharpKL
