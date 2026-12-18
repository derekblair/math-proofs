import SharpKLOutwardShape

namespace SharpKL
open Real Set

theorem outwardShapeClosed_anti_y {p : ℝ} (hp : 0≤p) (hp' : p<1) :
    AntitoneOn (outwardShapeClosed p) (Icc 0 1) := by
  rcases hp.eq_or_lt with he|hP
  · subst p
    let F := fun y : ℝ => y*log y+1-y
    have hD {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : HasDerivAt F (log y) y := by
      have h := (((Real.hasDerivAt_mul_log hy.1.ne').add_const (1:ℝ)).sub (hasDerivAt_id y))
      convert h using 1
      · funext w
        rfl
      · ring
    suffices h : AntitoneOn F (Icc 0 1) by
      intro x hx y hy hxy
      simpa [outwardShapeClosed,F] using h hx hy hxy
    have hC : Continuous F := (Real.continuous_mul_log.add continuous_const).sub continuous_id
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hC.continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      exact (hD hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hD hy).deriv]
      exact log_nonpos hy.1.le hy.2.le
  intro x hx y hy hxy
  simp only [outwardShapeClosed,ite_eq_right hP.ne']
  have hArg {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : p*r ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hP.le hr.1,
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 hP.le : p*r≤p).trans hp'.le⟩
  have h := (unitLowerKL_anti hP hp') (hArg hx) (hArg hy) (mul_le_mul_of_nonneg_left hxy hP.le)
  have hEq (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : unitLowerKL p (p*r)=p*outwardShape p r := by
    have hh := outwardZ_shape (σ:=1) hP hp' hr
    simpa only [outwardZ,one_mul] using hh
  rw [hEq _ hy,hEq _ hx] at h
  exact le_of_mul_le_mul_left h hP

theorem outwardShapeClosed_at_one (p : ℝ) : outwardShapeClosed p 1=0 := by
  unfold outwardShapeClosed outwardShape
  split <;> simp

theorem outwardShapeClosed_nonneg {p y : ℝ} (hp : 0≤p) (hp' : p<1)
    (hy : y ∈ Icc (0:ℝ) 1) : 0≤outwardShapeClosed p y := by
  have h := outwardShapeClosed_anti_y hp hp' hy (show (1:ℝ) ∈ Icc 0 1 from ⟨by norm_num,le_rfl⟩) hy.2
  rwa [outwardShapeClosed_at_one] at h

/-- The exact lower and upper scores used on a rectangular outward cell. -/
theorem outward_score_box {p₀ p₁ p y₀ y₁ y a₀ a₁ a : ℝ}
    (hp₀ : 0≤p₀) (hp₁ : p₁<1) (hp : p ∈ Icc p₀ p₁)
    (hy₀ : 0≤y₀) (hy₁ : y₁≤1) (hy : y ∈ Icc y₀ y₁)
    (ha₀ : 0≤a₀) (ha : a ∈ Icc a₀ a₁) :
    a₀*outwardShapeClosed p₀ y₁ ≤ a*outwardShapeClosed p y ∧
    a*outwardShapeClosed p y ≤ a₁*outwardShapeClosed p₁ y₀ := by
  have hpp : p₀≤p₁ := hp.1.trans hp.2
  have hyy : y₀≤y₁ := hy.1.trans hy.2
  have hyU : y ∈ Icc (0:ℝ) 1 := ⟨hy₀.trans hy.1,hy.2.trans hy₁⟩
  have hyL : y₀ ∈ Icc (0:ℝ) 1 := ⟨hy₀,hyy.trans hy₁⟩
  have hyH : y₁ ∈ Icc (0:ℝ) 1 := ⟨hy₀.trans hyy,hy₁⟩
  have hpL : p₀ ∈ Icc (0:ℝ) p₁ := ⟨hp₀,hpp⟩
  have hpM : p ∈ Icc (0:ℝ) p₁ := ⟨hp₀.trans hp.1,hp.2⟩
  have hpH : p₁ ∈ Icc (0:ℝ) p₁ := ⟨hp₀.trans hpp,le_rfl⟩
  have hA := (outwardShapeClosed_mono_p hp₁ hyH hpL hpM hp.1).trans
    (outwardShapeClosed_anti_y hpM.1 (hpM.2.trans_lt hp₁) hyU hyH hy.2)
  have hB := (outwardShapeClosed_anti_y hpM.1 (hpM.2.trans_lt hp₁) hyL hyU hy.1).trans
    (outwardShapeClosed_mono_p hp₁ hyL hpM hpH hp.2)
  exact ⟨mul_le_mul ha.1 hA (outwardShapeClosed_nonneg hp₀ (hpp.trans_lt hp₁) hyH) (ha₀.trans ha.1),
         mul_le_mul ha.2 hB (outwardShapeClosed_nonneg hpM.1 (hpM.2.trans_lt hp₁) hyU)
           (ha₀.trans (ha.1.trans ha.2))⟩

theorem jacWeight_box {p p₁ y y₁ : ℝ} (hp : 0≤p) (hp' : p≤p₁)
    (hp₁ : p₁<1) (hy : 0≤y) (hy' : y≤y₁) (hy₁ : y₁≤1) :
    jacWeight p y≤jacWeight p₁ y₁ := by
  have hP1 : 0≤p₁ := hp.trans hp'
  have hm : p₁*y₁≤p₁ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy₁ hP1
  have hpY : p*y≤p₁*y₁ := mul_le_mul hp' hy' hy hP1
  unfold jacWeight
  exact inv_anti₀ (sqrt_pos.mpr (by linarith only [hm,hp₁]))
    (sqrt_le_sqrt (sub_le_sub_left hpY 1))

#print axioms outwardShapeClosed_anti_y
#print axioms outward_score_box
#print axioms jacWeight_box
end SharpKL
