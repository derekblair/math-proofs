import Mathlib

namespace TwinWidthCounting

def Clique {α : Type*} (E : α → α → Prop) (s : Set α) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ≠ y → E x y

/-- On red-disconnected occupied supports, all black cross pairs
allow independent clique choices inside the two components. -/
theorem clique_union {α : Type*} (E : α → α → Prop)
    (sym : ∀ ⦃x y⦄, E x y → E y x) (S T : Set α)
    (cross : ∀ ⦃x y⦄, x ∈ S → y ∈ T → E x y) :
    Clique E (S ∪ T) ↔ Clique E S ∧ Clique E T := by
  constructor
  · intro h
    constructor
    · intro x y hx hy hxy
      exact h (Or.inl hx) (Or.inl hy) hxy
    · intro x y hx hy hxy
      exact h (Or.inr hx) (Or.inr hy) hxy
  · rintro ⟨hs, ht⟩ x y (hx | hx) (hy | hy) hxy
    · exact hs hx hy hxy
    · exact cross hx hy
    · exact sym (cross hy hx)
    · exact ht hx hy hxy

/-- A white cross pair with nonempty occupancy in both parts
forces an infeasible state. -/
theorem forbidden_cross {α : Type*} (E : α → α → Prop) (S T : Set α)
    {x y : α} (hx : x ∈ S) (hy : y ∈ T) (hxy : x ≠ y)
    (white : ¬ E x y) :
    ¬ Clique E (S ∪ T) := by
  intro h
  exact white (h (Or.inl hx) (Or.inr hy) hxy)

#print axioms clique_union
#print axioms forbidden_cross
end TwinWidthCounting
