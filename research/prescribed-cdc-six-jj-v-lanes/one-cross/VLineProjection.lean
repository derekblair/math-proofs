import Std

namespace VLineProjection
universe u v
variable {X : Type u} {Q : Type v}

def saturation (project : X → Q) (code : Q → Prop) (x : X) : Prop :=
  code (project x)

def close (swap : X → X) (S : X → Prop) (x : X) : Prop := S x ∨ S (swap x)

theorem exists_match_iff (project : X → Q) (code : Q → Prop)
    (swap : X → X) (opposite : X → Prop)
    (stable : ∀ x, opposite (swap x) ↔ opposite x) :
    (∃ x, opposite x ∧ close swap (saturation project code) x) ↔
    (∃ x, opposite x ∧ code (project x)) := by
  constructor
  · rintro ⟨x, hx, ha | hb⟩
    · exact ⟨x, hx, ha⟩
    · exact ⟨swap x, (stable x).mpr hx, hb⟩
  · rintro ⟨x, hx, ha⟩
    exact ⟨x, hx, Or.inl ha⟩
end VLineProjection
