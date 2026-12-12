import Mathlib.Data.Finset.Card

namespace SumnerMedian

theorem glue {P C V : Type*}
    {pattern : P ⊕ C → P ⊕ C → Prop} {arc : V → V → Prop}
    (spine : P → V) (branch : C → V)
    (hi : Function.Injective spine) (hj : Function.Injective branch)
    (apart : ∀ p c, spine p ≠ branch c)
    (pp : ∀ p q, pattern (.inl p) (.inl q) → arc (spine p) (spine q))
    (cc : ∀ p q, pattern (.inr p) (.inr q) → arc (branch p) (branch q))
    (out : ∀ p c, pattern (.inl p) (.inr c) → arc (spine p) (branch c))
    (inn : ∀ c p, pattern (.inr c) (.inl p) → arc (branch c) (spine p)) :
    ∃ f : P ⊕ C → V, Function.Injective f ∧ (∀ x y, pattern x y → arc (f x) (f y)) ∧
      (∀ x, f (.inl x) = spine x) ∧ (∀ y, f (.inr y) = branch y) := by
  refine ⟨Sum.elim spine branch, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · intro x y e
    cases x with
    | inl p =>
      cases y with
      | inl q => exact congrArg Sum.inl (hi e)
      | inr c => exact (apart p c e).elim
    | inr c =>
      cases y with
      | inl p => exact (apart p c e.symm).elim
      | inr d => exact congrArg Sum.inr (hj e)
  · intro x y
    cases x <;> cases y
    · exact pp _ _
    · exact out _ _
    · exact inn _ _
    · exact cc _ _

#print axioms glue
end SumnerMedian
