import Std

namespace TauClosure

theorem hits_closed_under_involution {α : Type} (s : α → α)
    (allowed good : α → Prop)
    (stable : ∀ a, allowed (s a) ↔ allowed a) :
    (∃ a, allowed a ∧ (good a ∨ good (s a))) ↔
      ∃ a, allowed a ∧ good a := by
  constructor
  · rintro ⟨a, ha, hm | hm⟩
    · exact ⟨a, ha, hm⟩
    · exact ⟨s a, (stable a).mpr ha, hm⟩
  · rintro ⟨a,ha,hm⟩
    exact ⟨a,ha,Or.inl hm⟩

theorem exact_fixed_marker_inverse {α β γ : Type} (marker : α → β)
    (targets : β → γ → Prop) (shift : α → γ → γ)
    (oldA : α → Prop) (oldB : γ → Prop) :
    (∃ a b, oldA a ∧ oldB b ∧ targets (marker a) (shift a b)) ↔
    (∃ b, oldB b ∧ ∃ a, oldA a ∧ targets (marker a) (shift a b)) := by
  constructor
  · rintro ⟨a,b,ha,hb,ht⟩
    exact ⟨b,hb,a,ha,ht⟩
  · rintro ⟨b,hb,a,ha,ht⟩
    exact ⟨a,b,ha,hb,ht⟩

#print axioms hits_closed_under_involution
#print axioms exact_fixed_marker_inverse
end TauClosure
