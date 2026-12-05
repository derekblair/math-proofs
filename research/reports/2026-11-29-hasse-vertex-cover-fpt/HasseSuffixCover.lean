import Mathlib

namespace HasseSuffixCover

/-- An upper set does not create new Hasse edges in the induced order. -/
theorem covBy_of_upper_subtype {V : Type*} [PartialOrder V]
    (U : Set V) (up : IsUpperSet U) {a b : U} (h : a ⋖ b) :
    a.val ⋖ b.val := by
  refine ⟨h.lt, ?_⟩
  intro c hac hcb
  exact h.2 (show a < (⟨c, up hac.le a.property⟩ : U) from hac)
    (show (⟨c, up hac.le a.property⟩ : U) < b from hcb)

/-- A Hasse cover can be restricted to every linear-extension suffix. -/
theorem restrict_hasse_cover {V : Type*} [PartialOrder V]
    (H U : Set V) (up : IsUpperSet U)
    (cover : ∀ ⦃a b : V⦄, a ⋖ b → a ∈ H ∨ b ∈ H)
    {a b : U} (h : a ⋖ b) : a.val ∈ H ∨ b.val ∈ H :=
  cover (covBy_of_upper_subtype U up h)

#print axioms covBy_of_upper_subtype
#print axioms restrict_hasse_cover
end HasseSuffixCover
