import MathProofs.DyadicRank.MomentTwinNameCost
import MathProofs.DyadicRank.MomentTwinDiagonal

/-! The first scatter orders columns. Its transpose orders rows.
Once sorted, equal supports give equal dictionary keys regardless
of the order and multiplicities of the original lists. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Finset Sieve.Pinned
open Route (Input)
variable {n : ℕ}

theorem mem_transpose (B : Input n) (x y : Fin n) :
    x ∈ (transpose B).1 y ↔ y ∈ B x := by
  simp [transpose_eq]

theorem columns_eq (B : Input n) (x y : Fin n) :
    (transpose B).1 x = (transpose B).1 y ↔ sources B x = sources B y := by
  constructor
  · intro h
    ext a
    simp only [sources,mem_filter,mem_univ,true_and,← mem_transpose B,h]
  · intro h
    have he : (fun a => decide (x ∈ B a)) = (fun a => decide (y ∈ B a)) := by
      funext a
      have hs (z : Fin n) : z ∈ B a ↔ a ∈ sources B z := by simp [sources]
      have hv : x ∈ B a ↔ y ∈ B a := by rw [hs x,h,← hs y]
      simp only [hv]
    rw [transpose_eq,transpose_eq,he]

theorem twice (B : Input n) (x : Fin n) :
    sources (transpose B).1 x = (B x).toFinset := by
  ext y
  simp [sources,mem_transpose]

def canonical (B : Input n) : Maps n :=
  let V := (transpose B).1
  ⟨names (transpose V).1,names V⟩

theorem canonical_left (B : Input n) (x y : Fin n) :
    (canonical B).left x = (canonical B).left y ↔ (B x).toFinset = (B y).toFinset := by
  dsimp only [canonical]
  rw [names_iff,columns_eq,twice,twice]

theorem canonical_right (B : Input n) (x y : Fin n) :
    (canonical B).right x = (canonical B).right y ↔ sources B x = sources B y :=
  (names_iff (transpose B).1 x y).trans (columns_eq B x y)

theorem canonical_valid (B : Input n) : (canonical B).Valid B := by
  constructor
  · intro x
    rw [← twice B x,← twice B ((canonical B).left x),← columns_eq]
    exact (names_hit (transpose (transpose B).1).1 x).symm
  · intro y
    rw [← columns_eq]
    exact (names_hit (transpose B).1 y).symm

end DyadicRank.MomentTwin
