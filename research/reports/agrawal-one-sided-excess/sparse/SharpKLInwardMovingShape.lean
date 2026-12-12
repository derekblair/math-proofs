import SharpKLOutwardHighIntensity

namespace SharpKL
open Real Set

noncomputable def meanStep (p c : ℝ) : ℝ := p+(1-p)*c

/-- The inward scalar score in the mean-moving coordinate c. -/
noncomputable def inwardShape (p c : ℝ) : ℝ :=
    let r := meanStep p c
    r*(log r-log p)+(1-r)*log (1-c)

private theorem meanStep_mem {p c : ℝ} (hp : 0≤p) (hp' : p≤1) (hc : c∈Icc (0:ℝ) 1) :
    meanStep p c∈Icc p 1 := by
  have h0 : 0≤1-p := sub_nonneg.mpr hp'
  have h1 := mul_le_mul_of_nonneg_left hc.2 h0
  unfold meanStep
  exact ⟨le_add_of_nonneg_right (mul_nonneg h0 hc.1),by linarith only [h1]⟩

theorem inwardShape_eq_unit {p c : ℝ} (hp : 0<p) (hp' : p<1) (hc : c∈Icc (0:ℝ) 1) :
    inwardShape p c=unitKL p (meanStep p c) := by
  have hEq : 1-meanStep p c=(1-p)*(1-c) := by unfold meanStep; ring
  unfold inwardShape unitKL
  dsimp only
  rcases hc.2.eq_or_lt with he|hC
  · rw [he]
    have h1 : meanStep p 1=1 := by unfold meanStep; ring
    simp [h1]
  rw [hEq,Real.log_mul (sub_pos.mpr hp').ne' (sub_pos.mpr hC).ne']
  ring

theorem inwardShape_hasDerivAt {p c : ℝ} (hp : 0<p) (hp' : p<1) (hc : c∈Icc (0:ℝ) 1) :
    HasDerivAt (fun t => inwardShape t c)
      ((1-c)*(log (meanStep p c)-log p-log (1-c))-c/p) p := by
  have hpr : 0<meanStep p c := hp.trans_le (meanStep_mem hp.le hp'.le hc).1
  have hA := (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
  have hR : HasDerivAt (fun t => meanStep t c) (1-c) p := by
    have h := (hasDerivAt_id p).add (hA.mul_const c)
    convert h using 1
    · rfl
    · ring
  have hL := ((Real.hasDerivAt_log hpr.ne').comp p hR).sub (Real.hasDerivAt_log hp.ne')
  have hW := ((hasDerivAt_const p (1:ℝ)).sub hR).mul_const (log (1-c))
  have h := (hR.mul hL).add hW
  convert h using 1
  · rfl
  · change (1-c)*(log (meanStep p c)-log p-log (1-c))-c/p =
      (1-c)*(log (meanStep p c)-log p)+
        meanStep p c*((meanStep p c)⁻¹*(1-c)-p⁻¹)+(0-(1-c))*log (1-c)
    have hE : meanStep p c*((meanStep p c)⁻¹*(1-c)-p⁻¹)=1-c-meanStep p c/p := by
      field_simp [hp.ne',hpr.ne'] <;> ring
    have hF : meanStep p c/p=1-c+c/p := by
      unfold meanStep
      field_simp [hp.ne'] <;> ring
    rw [hE,hF]
    ring

theorem inwardShape_antitone_p {u v c : ℝ} (hu : 0<u) (hv : v<1)
    (hc : c∈Icc (0:ℝ) 1) :
    AntitoneOn (fun t => inwardShape t c) (Icc u v) := by
  have hD (p : ℝ) (hp : p∈Icc u v) :=
    inwardShape_hasDerivAt (hu.trans_le hp.1) (hp.2.trans_lt hv) hc
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun p hp => (hD p hp).continuousAt.continuousWithinAt)
  · intro p hp
    exact (hD p (interior_subset hp)).differentiableAt.differentiableWithinAt
  · intro p hp
    have hpI : p∈Icc u v := interior_subset hp
    rw [(hD p hpI).deriv]
    have hp0 : 0<p := hu.trans_le hpI.1
    have hp1 : p<1 := hpI.2.trans_lt hv
    rcases hc.2.eq_or_lt with he|hC
    · rw [he,sub_self,zero_mul,zero_sub]
      have h : 0≤(1:ℝ)/p := by positivity
      linarith only [h]
    have hR : 0<meanStep p c := hp0.trans_le (meanStep_mem hp0.le hp1.le hc).1
    have h1 : 0<1-c := sub_pos.mpr hC
    have hlog := log_le_sub_one_of_pos (show 0<meanStep p c/(p*(1-c)) by positivity)
    rw [Real.log_div hR.ne' (by positivity : p*(1-c)≠0),
      Real.log_mul hp0.ne' h1.ne'] at hlog
    have hq : (1-c)*(meanStep p c/(p*(1-c))-1)=c/p := by
      unfold meanStep
      field_simp [hp0.ne',h1.ne']
      ring
    have h := mul_le_mul_of_nonneg_left hlog h1.le
    rw [hq] at h
    linarith only [h]

theorem inwardShape_mono_c {p : ℝ} (hp : 0<p) (hp' : p<1) :
    MonotoneOn (inwardShape p) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  rw [inwardShape_eq_unit hp hp' hx,inwardShape_eq_unit hp hp' hy]
  apply unitKL_mono hp hp' (meanStep_mem hp.le hp'.le hx) (meanStep_mem hp.le hp'.le hy)
  unfold meanStep
  have hm := mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hp'.le)
  linarith only [hm]

#print axioms inwardShape_eq_unit
#print axioms inwardShape_antitone_p
#print axioms inwardShape_mono_c
end SharpKL
