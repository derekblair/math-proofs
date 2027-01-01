import MathProofs.DyadicRank.MomentIsland
import MathProofs.DyadicRank.MomentTwinPartners

/-! A peer marking the diagonal is a listed neighbour. Inside a
closed colour both of the compared rows stay unchanged. Outside
the colour an empty row cannot acquire a diagonal mark. -/
noncomputable section
namespace DyadicRank.MomentIsland
open MomentTwin (augment off_diag mixed mixed_iff uniform)
open Route (Input)
variable {n : ℕ} {N : Input n} {f : Fin n → Bool} {b : Bool} {x : Fin n}

theorem closed_aug (hc : Closed N f) (D : Fin n → Bool) : Closed (augment N D) f := by
  intro x y h
  by_cases he : y = x
  · rw [he]
  · exact hc x y ((off_diag N D he).mp h)

theorem mixed_local (hc : Closed N f) (hx : f x = b) :
    mixed (part N f b) x = mixed N x := by
  have hu (z : Fin n) (hz : f z = b) : uniform (part N f b) true z = uniform N true z := by
    simp [uniform,augment,part,hz]
  rw [Bool.eq_iff_iff,mixed_iff,mixed_iff,hu x hx]
  constructor
  · rintro ⟨y,hy,he⟩
    have ha := ((mem_part N f b x y).mp hy).1
    rw [hu y ((hc x y ha).symm.trans hx)] at he
    exact ⟨y,ha,he⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨y,(mem_part N f b x y).mpr ⟨hy,hx⟩,?_⟩
    rw [hu y ((hc x y hy).symm.trans hx)]
    exact he

theorem mixed_part (hc : Closed N f) (b : Bool) :
    augment (part N f b) (mixed (part N f b)) = part (augment N (mixed N)) f b := by
  funext x
  change (if mixed (part N f b) x then x :: part N f b x else part N f b x) = _
  by_cases hx : f x = b
  · rw [mixed_local hc hx]
    simp [part,augment,hx]
  · have hn : ¬ mixed (part N f b) x = true := by
      rw [mixed_iff]
      simp [part,hx]
    rw [ite_eq_right hn]
    simp [part,hx]

end DyadicRank.MomentIsland
