namespace AgrawalIV1
open Real Set
theorem neg_log_one_sub_le_second {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    -log (1-u) ≤ u+u^2/(2*(1-u)) := by
  let f := fun x : ℝ => x+x^2/(2*(1-x))+log (1-x)
  have hd (x : ℝ) (hx : x<1) : HasDerivAt f (x^2/(2*(1-x)^2)) x := by
    have h := hasDerivAt_id x
    have h1 := h.const_sub 1
    have hp : 0 < 1-x := sub_pos.2 hx
    have H := (h.add ((h.pow 2).div ((h1.const_mul 2)) (by positivity))).add
      ((Real.hasDerivAt_log hp.ne').comp x h1)
    convert H using 1
    · rfl
    · simp [id_eq]
      field_simp [hp.ne']
      ring
  have hF : MonotoneOn f (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      exact (hd x (hx.2.trans_lt hu')).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hd x (hx.2.trans hu')).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x (hx.2.trans hu')).deriv]
      positivity
  have hh := hF (show (0:ℝ) ∈ Icc 0 u from ⟨le_rfl,hu⟩)
    (show u ∈ Icc 0 u from ⟨hu,le_rfl⟩) hu
  dsimp [f] at hh
  norm_num at hh
  linarith only [hh]

#print axioms neg_log_one_sub_le_second
end AgrawalIV1
