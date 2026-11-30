import Std

namespace EarlyWitness
universe u
variable {α : Type u}

theorem ordinary_orientation_enough (P Q : α → Prop) (tau : α → α)
    (stable : ∀ a, Q (tau a) ↔ Q a) :
    (∃ a, P a ∧ (Q a ∨ Q (tau a))) ↔ (∃ a, P a ∧ Q a) := by
  constructor
  · rintro ⟨x, hx, h | h⟩
    · exact ⟨x, hx, h⟩
    · exact ⟨x, hx, (stable x).mp h⟩
  · rintro ⟨x, hx, hxq⟩
    exact ⟨x, hx, Or.inl hxq⟩
end EarlyWitness
