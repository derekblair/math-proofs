import MathProofs.DyadicRank.StoredPivotReplay

/-! One final scan of the selected supports supplies every target
row. The coefficients needed for the span argument are proof data
only. Interpolation itself starts with the zero vector. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Matrix Finset
variable {I J K : Type} [Field K] [DecidableEq K] [LinearOrder I] [LinearOrder J]
  [Fintype I]

set_option maxHeartbeats 800000 in
theorem replay_spec (R : I → Finset J) (js : List J) (P : Matrix I I K)
    (hz : ∀ y, y ∉ js → ∀ x, (P * mat K R) x y = 0)
    (v : J → K) (c d : I → K) (he : ∀ y, v y - value (mat K R) c y =
      value (P * mat K R) d y) :
    ∀ y, value (mat K R) (replay (mat K R) v (scan R js P) c) y = v y := by
  induction js generalizing P c with
  | nil =>
    intro y
    have h := he y
    have ht : value (P * mat K R) d y = 0 := by
      simp [value,hz y (by simp)]
    rw [ht] at h
    exact (sub_eq_zero.mp h).symm
  | cons j js ih =>
    intro z
    simp only [scan]
    split
    next h =>
      refine ih (P := P) (c := c) ?_ he z
      intro y hy x
      by_cases hyj : y = j
      · subst y
        simpa [sample_eq] using List.find?_eq_none.mp h x (by simp)
      · exact hz y (by simp [hyj,hy]) x
    next i h =>
      have hp : (P * mat K R) i j ≠ 0 := by simpa [sample_eq] using List.find?_some h
      rw [replay]
      let Q := update P (sample R P j) (fun k => P i k / sample R P j i)
      have hb : Q * mat K R = residual (P * mat K R) i j := update_eq R P i j
      refine ih (P := Q) (c := correct (mat K R) v c j (fun k => P i k / sample R P j i))
        (by rw [hb]; exact clear_column hp hz) ?_ z
      rw [hb]
      exact correct_step R P v c d i j he

def interpolate (R : I → Finset J) (v : J → K) :=
  replay (mat K R) v (run K R) 0

theorem interpolate_spec (R : I → Finset J) (v : J → K) (hv : v ∈ Pivot.space (mat K R)) :
    ∀ y, value (mat K R) (interpolate R v) y = v y := by
  have h : v ∈ LinearMap.range (mat K R).vecMulLinear := by
    rw [range_vecMulLinear]
    exact hv
  obtain ⟨d,hd⟩ := h
  refine replay_spec R _ _ (missing R) v 0 d ?_
  intro y
  rw [Matrix.one_mul,show value (mat K R) (0 : I → K) y = 0 by simp [value],sub_zero]
  exact (congrFun hd y).symm

end DyadicRank.StoredPivot
