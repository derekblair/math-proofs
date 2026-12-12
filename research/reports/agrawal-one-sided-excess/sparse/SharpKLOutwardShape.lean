import SharpKLInwardLattice

namespace SharpKL
open Real Set

noncomputable def outwardShape (p y : ℝ) : ℝ :=
    y*log y + (p⁻¹-y)*(log (1-p*y)-log (1-p))

theorem outwardZ_shape {p σ y : ℝ} (hp : 0<p) (_hp' : p<1)
    (hy : y ∈ Icc (0:ℝ) 1) : outwardZ p σ y=(σ*p)*outwardShape p y := by
  unfold outwardZ unitLowerKL
  have hM : p*y≤p := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 hp.le
  rw [min_eq_right hM]
  unfold unitKL outwardShape
  rcases hy.1.eq_or_lt with he|he
  · rw [←he]
    simp only [mul_zero,sub_zero,log_one,zero_mul,zero_add]
    field_simp [hp.ne']
  rw [Real.log_mul hp.ne' he.ne']
  field_simp [hp.ne']
  ring

theorem outwardShape_p_deriv {p y : ℝ} (hp : 0<p) (hp' : p<1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => outwardShape t y)
      ((p*(1-y)/(1-p)-(log (1-p*y)-log (1-p)))/p^2) p := by
  have hM : p*y≤p := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 hp.le
  have h1 : 0<1-p := sub_pos.mpr hp'
  have h2 : 0<1-p*y := by linarith only [hM,hp']
  have hId := hasDerivAt_id p
  have hA := (hasDerivAt_const p (1:ℝ)).sub (hId.mul_const y)
  have hB := (hasDerivAt_const p (1:ℝ)).sub hId
  have hL := ((hasDerivAt_log h2.ne').comp p hA).sub ((hasDerivAt_log h1.ne').comp p hB)
  have hV := (hId.inv hp.ne').sub_const y
  have hv := (hasDerivAt_const p (y*log y)).add (hV.mul hL)
  convert hv using 1
  · rfl
  · simp only [Pi.sub_apply,Pi.inv_apply,Function.comp_apply,id_eq]
    field_simp [hp.ne',h1.ne',h2.ne']
    ring

theorem outwardShape_mono_p {u v y : ℝ} (hu : 0<u) (hv : v<1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    MonotoneOn (fun t => outwardShape t y) (Icc u v) := by
  have hD (p : ℝ) (hp : p ∈ Icc u v) :=
    outwardShape_p_deriv (hu.trans_le hp.1) (hp.2.trans_lt hv) hy
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun p hp => (hD p hp).continuousAt.continuousWithinAt)
  · intro p hp
    exact (hD p (interior_subset hp)).differentiableAt.differentiableWithinAt
  · intro p hp
    have hP : p ∈ Icc u v := interior_subset hp
    rw [(hD p hP).deriv]
    have hp0 : 0<p := hu.trans_le hP.1
    have hp1 : p<1 := hP.2.trans_lt hv
    have h1 : 0<1-p := sub_pos.mpr hp1
    have hM : p*y≤p := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 hp0.le
    have h2 : 0<1-p*y := by linarith only [hM,hp1]
    have hh := log_le_sub_one_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne'] at hh
    have hR : (1-p*y)/(1-p)-1=p*(1-y)/(1-p) := by field_simp [h1.ne']; ring
    rw [hR] at hh
    exact div_nonneg (sub_nonneg.mpr hh) (sq_nonneg _)

theorem outwardShape_poisson_lower {p y : ℝ} (hp : 0<p) (hp' : p<1)
    (hy : y ∈ Icc (0:ℝ) 1) : y*log y+1-y≤outwardShape p y := by
  have hM : p*y≤p := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 hp.le
  have h1 : 0<1-p := sub_pos.mpr hp'
  have h2 : 0<1-p*y := by linarith only [hM,hp']
  let R := (1-p*y)/(1-p)
  have hR : 0<R := div_pos h2 h1
  have hT : p⁻¹-y=(1-p*y)/p := by field_simp [hp.ne']
  have hT0 : 0≤p⁻¹-y := by rw [hT]; positivity
  have he : (p⁻¹-y)*(1-R⁻¹)=1-y := by
    dsimp [R]
    field_simp [hp.ne',h1.ne',h2.ne']
    ring
  have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hR) hT0
  rw [he] at h
  unfold outwardShape
  dsimp [R] at h
  rw [Real.log_div h2.ne' h1.ne'] at h
  linarith only [h]

/-- Includes the exact Poisson-limit row used as the lower edge of the
first probability interval. -/
noncomputable def outwardShapeClosed (p y : ℝ) : ℝ :=
    if p=0 then y*log y+1-y else outwardShape p y

theorem outwardShapeClosed_mono_p {b y : ℝ} (hb : b<1) (hy : y ∈ Icc (0:ℝ) 1) :
    MonotoneOn (fun p => outwardShapeClosed p y) (Icc 0 b) := by
  intro p hp q hq hpq
  rcases hp.1.eq_or_lt with he|hP
  · subst p
    rcases hq.1.eq_or_lt with he|hQ
    · subst q; exact le_rfl
    simp only [outwardShapeClosed,ite_eq_right hQ.ne']
    exact outwardShape_poisson_lower hQ (hq.2.trans_lt hb) hy
  have hQ : 0<q := hP.trans_le hpq
  simp only [outwardShapeClosed,ite_eq_right hP.ne',ite_eq_right hQ.ne']
  exact outwardShape_mono_p hP (hq.2.trans_lt hb) hy ⟨le_rfl,hpq⟩ ⟨hpq,le_rfl⟩ hpq

#print axioms outwardZ_shape
#print axioms outwardShape_mono_p
#print axioms outwardShapeClosed_mono_p
end SharpKL
