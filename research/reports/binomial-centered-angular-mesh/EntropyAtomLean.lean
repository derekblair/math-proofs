
open Real Set

namespace AgrawalIV1

noncomputable def entropyAtom (z : ℝ) : ℝ := z*log z-z+1

private theorem entropyAtom_hasDerivAt {z : ℝ} (hz : 0 < z) :
    HasDerivAt entropyAtom (log z) z := by
  have h := hasDerivAt_id z
  convert ((h.mul (hasDerivAt_log hz.ne')).sub h).add_const 1 using 1
  · rfl
  · simp [id_eq, hz.ne']

private theorem log_Rat_upper {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    log z ≤ 2*(z-1)/(z+1) := by
  let F : ℝ → ℝ := fun u => log u - (2*(u-1)/(u+1))
  have hD (u : ℝ) (hu : 0 < u) :
      HasDerivAt F ((u-1)^2/(u*(u+1)^2)) u := by
    have h := hasDerivAt_id u
    have hu1 : u+1 ≠ 0 := by positivity
    convert (hasDerivAt_log hu.ne').sub
      ((((h.sub_const 1).const_mul 2).div (h.add_const 1) hu1)) using 1
    · rfl
    · simp only [id_eq]
      field_simp [hu.ne',hu1]
      <;> ring
  have hmono : MonotoneOn F (Icc z 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun u hu => (hD u (hz.trans_le hu.1)).continuousAt.continuousWithinAt
    · intro u hu
      have h' : u ∈ Icc z 1 := interior_subset hu
      exact (hD u (hz.trans_le h'.1)).differentiableAt.differentiableWithinAt
    · intro u hu
      have h' : u ∈ Icc z 1 := interior_subset hu
      have h := hz.trans_le h'.1
      rw [(hD u h).deriv]
      positivity
  have hh := hmono (show z ∈ Icc z 1 from ⟨le_rfl,hz'⟩)
    (show (1:ℝ) ∈ Icc z 1 from ⟨hz',le_rfl⟩) hz'
  dsimp [F] at hh
  norm_num at hh
  linarith

/-- Pointwise quadratic-plus-negative-cubic entropy estimate including z = 0. -/
theorem entropyAtom_le_quadratic_cubic {z : ℝ} (hz : 0 ≤ z) :
    entropyAtom z ≤ (z-1)^2/2 + (max 0 (1-z))^3/2 := by
  rcases eq_or_lt_of_le hz with hzero | hz0
  · rw [← hzero]
    norm_num [entropyAtom]
  rcases le_total z 1 with h1 | h1
  · have hs := mul_le_mul_of_nonneg_left (log_Rat_upper hz0 h1) hz
    have hfrac : 1/(z+1) ≤ 1-z/2 := by
      apply (div_le_iff₀ (by positivity : 0 < z+1)).2
      nlinarith only [mul_nonneg hz (sub_nonneg.mpr h1)]
    calc
      entropyAtom z ≤ z*(2*(z-1)/(z+1))-z+1 := by unfold entropyAtom; linarith
      _ = (z-1)^2*(1/(z+1)) := by field_simp; ring
      _ ≤ (z-1)^2*(1-z/2) := mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
      _ = _ := by rw [max_eq_right (sub_nonneg.mpr h1)]; ring
  · let F : ℝ → ℝ := fun u => (u-1)^2/2-entropyAtom u
    have hD (u : ℝ) (hu : 0 < u) : HasDerivAt F (u-1-log u) u := by
      convert ((((hasDerivAt_id u).sub_const 1).pow 2).div_const 2).sub
        (entropyAtom_hasDerivAt hu) using 1
      · rfl
      · simp [id_eq]
    have hM : MonotoneOn F (Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · intro u hu
        have hu' : 1 ≤ u := hu
        exact (hD u (by linarith)).continuousAt.continuousWithinAt
      · intro u hu
        have h' : u ∈ Ici (1:ℝ) := interior_subset hu
        have h'' : 1 ≤ u := h'
        exact (hD u (by linarith)).differentiableAt.differentiableWithinAt
      · intro u hu
        have h' : u ∈ Ici (1:ℝ) := interior_subset hu
        have h'' : 1 ≤ u := h'
        have hpos : 0 < u := by linarith
        rw [(hD u hpos).deriv]
        exact sub_nonneg.mpr (log_le_sub_one_of_pos hpos)
    have hh := hM (show (1:ℝ) ∈ Ici 1 from mem_Ici.mpr le_rfl) (mem_Ici.mpr h1) h1
    dsimp [F] at hh
    norm_num [entropyAtom] at hh
    simpa [entropyAtom,max_eq_left (sub_nonpos.mpr h1)] using hh

#print axioms entropyAtom_le_quadratic_cubic
end AgrawalIV1
