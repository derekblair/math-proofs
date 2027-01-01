import MathProofs.HasseJump.CountingPairWidth

/-! # The least size-only width is attained at parameter zero

Independent private pairs have every permutation of their blocks
as an optimum. Their residual graph consists of isolated edges.
-/

namespace HasseJump.CountingPosition.Paired
open HasseTreedepth Param Finset
open AnchorOrder (Four fours countFour)

theorem attains (n : ℕ) : ∃ y : Four, fours.size y = 2*n ∧
    fours.param y = 0 ∧ countFour y = n.factorial := by
  let p : PosetCode := ⟨n,fun _ _ => false⟩
  have no (x y : Fin p.N) : ¬ p.rel x y := by
    change ¬ false = true
    decide
  have strict : IsStrictOrder _ p.rel :=
    { irrefl := fun x => no x x
      trans := fun x y _ a _ => False.elim (no x y a) }
  let D : StarDeletion (HasseAdj p.rel) (deletionSet p.N []) :=
    { center := id
      survives := fun _ h => h
      fixed := fun _ _ => rfl
      spoke := fun _ _ ne => False.elim (ne rfl)
      edge := fun x y _ _ e =>
        False.elim (e.elim (fun a => no x y a.1) (fun a => no y x a.1)) }
  have ok : Modulator.ValidList p.N [] := by simp [Modulator.ValidList,deletionSet]
  let z : Modulator.Source := ⟨(⟨p,strict⟩,[]),ok,⟨D⟩⟩
  have uniform : D.Uniform (fun _ => false) := fun _ _ ne => False.elim (ne rfl)
  let y : Four := ⟨Modulator.query z,coded_four p [] uniform⟩
  refine ⟨y,rfl,rfl,(Modulator.query_count z).trans ?_⟩
  change extCount p.rel univ = n.factorial
  rw [extCount_antichain (lt := p.rel) (fun x _ y _ => no x y),card_univ,Fintype.card_fin]

/-- Minimality is for a common width on a whole size class. -/
theorem least_width (n w : ℕ) :
    (∀ y : Four, fours.size y = 2*n → (countFour y).size ≤ w) ↔ span n ≤ w := by
  constructor
  · intro all
    obtain ⟨y,sz,_,top⟩ := attains n
    have bound := all y sz
    rw [top] at bound
    exact bound
  · intro bound y sz
    have small := count_bound y
    rw [show fours.size y / 2 = n by omega] at small
    exact (Nat.size_le_size small).trans bound

end HasseJump.CountingPosition.Paired
