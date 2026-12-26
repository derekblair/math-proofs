import SharpKLOutwardRightHigh
import SharpKLOutwardMassMonotone

namespace SharpKL
open Real Set SharpKL.Cover

theorem outward_shape_for_count {p q a : ℝ} (hp : 0<p) (hp' : p<1)
    (hq : 0<q) {j : ℕ} (hj : (j:ℝ)≤q) :
    outwardG p (a*q/p) ((j:ℝ)/q)=
      kernel ((a*q)*outwardShapeClosed p ((j:ℝ)/q)) := by
  have hJ : (j:ℝ)/q∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hq).2 hj⟩
  unfold outwardG
  rw [outwardZ_shape hp hp' hJ,outwardShapeClosed,if_neg hp.ne']
  congr 1
  field_simp [hp.ne']

theorem outward_count_score_range {p₀ p₁ p q₀ q₁ q a₀ a₁ a : ℝ} {j : ℕ}
    (hp₀ : 0≤p₀) (hp₁ : p₁<1) (hp : p∈Icc p₀ p₁)
    (hq₀ : 0<q₀) (hq : q∈Icc q₀ q₁) (hj : (j:ℝ)≤q)
    (ha₀ : 0≤a₀) (ha : a∈Icc a₀ a₁) :
    a₀*q₀*(if (j:ℝ)≤q₀ then outwardShapeClosed p₀ ((j:ℝ)/q₀) else 0)
      ≤ a*q*outwardShapeClosed p ((j:ℝ)/q) ∧
    a*q*outwardShapeClosed p ((j:ℝ)/q)≤a₁*q₁*outwardShapeClosed p₁ ((j:ℝ)/q₁) := by
  have hQ := hq₀.trans_le hq.1
  have hQ₁ := hQ.trans_le hq.2
  have hA := ha₀.trans ha.1
  have hr : (j:ℝ)/q∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hQ).2 hj⟩
  have hr₁ : (j:ℝ)/q₁∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hQ₁).2 (hj.trans hq.2)⟩
  have hY₀ : (j:ℝ)/q₁≤(j:ℝ)/q :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hQ hq.2
  have hAU : a*q≤a₁*q₁ := mul_le_mul ha.2 hq.2 hQ.le (hA.trans ha.2)
  have hAL : a₀*q₀≤a*q := mul_le_mul ha.1 hq.1 hq₀.le hA
  constructor
  · split
    · rename_i h
      have hY₁ : (j:ℝ)/q≤(j:ℝ)/q₀ :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq₀ hq.1
      exact (outward_score_box hp₀ hp₁ hp hr₁.1 ((div_le_one hq₀).2 h) ⟨hY₀,hY₁⟩
        (show 0≤a₀*q₀ by positivity) ⟨hAL,hAU⟩).1
    · rw [mul_zero]
      exact mul_nonneg (mul_nonneg hA hQ.le) (outwardShapeClosed_nonneg (hp₀.trans hp.1)
        (hp.2.trans_lt hp₁) hr)
  · exact (outward_score_box hp₀ hp₁ hp hr₁.1 hr.2 ⟨hY₀,le_rfl⟩
      (show 0≤a₀*q₀ by positivity) ⟨hAL,hAU⟩).2

#print axioms outward_count_score_range
end SharpKL
