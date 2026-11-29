import Mathlib

namespace ModularPrefix

variable {V T : Type*} [PartialOrder V] [PartialOrder T]

/-- A feasible prefix exhausts an ideal of quotient types. Every quotient
type has at least one vertex, and all predecessor vertices are smaller. -/
theorem exhausted_isLower (tag : V → T) (onto : Function.Surjective tag)
    (cross : ∀ x y, tag x < tag y → x < y) (I : Set V) (ideal : IsLowerSet I) :
    IsLowerSet {a | ∀ x, tag x = a → x ∈ I} := by
  intro a b hba ha x hx
  rcases hba.lt_or_eq with h|h
  · obtain ⟨y, hy⟩ := onto a
    exact ideal (le_of_lt (cross x y (by simpa [hx,hy] using h))) (ha y hy)
  · exact ha x (hx.trans h)

theorem survivors_isUpper (tag : V → T) (onto : Function.Surjective tag)
    (cross : ∀ x y, tag x < tag y → x < y) (I : Set V) (ideal : IsLowerSet I) :
    IsUpperSet {a | ∃ x, tag x = a ∧ x ∉ I} := by
  classical
  have he := exhausted_isLower tag onto cross I ideal
  intro a b hab ex
  by_contra h
  have hob : ∀ x, tag x = b → x ∈ I := by
    intro x hx
    by_contra hn
    exact h ⟨x,hx,hn⟩
  have hoa : ∀ x, tag x = a → x ∈ I := he hab hob
  obtain ⟨x,hx,hn⟩ := ex
  exact hn (hoa x hx)

#print axioms exhausted_isLower
#print axioms survivors_isUpper
end ModularPrefix
