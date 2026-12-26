import Mathlib

namespace BlockAdditiveCoreTSP

theorem tiltFactor (t z : ℚ) (ht : t ≠ 0) :
    (4*t^2)*(1+z/(2*t))^2 = (2*t+z)^2 := by
  field_simp
  ring

/-- In the two-layer representation, each scored edge goes from a row port to
a column port, and each bridge uses the reverse direction. Balancing at each
port is exactly the transportation margin constraint. -/
theorem balanceIffMargins {α β : Type*} [Fintype α] [Fintype β]
    (scored : α → β → ℕ) (bridge : β → α → ℕ) :
    (∀ x : α ⊕ β,
      (match x with
        | .inl a => ∑ b, scored a b
        | .inr b => ∑ a, bridge b a) =
      (match x with
        | .inl a => ∑ b, bridge b a
        | .inr b => ∑ a, scored a b)) ↔
    (∀ a, (∑ b, scored a b) = ∑ b, bridge b a) ∧
    (∀ b, (∑ a, scored a b) = ∑ a, bridge b a) := by
  constructor
  · intro h
    exact ⟨fun a => h (.inl a), fun b => (h (.inr b)).symm⟩
  · rintro ⟨hr, hc⟩ (a | b)
    · exact hr a
    · exact (hc b).symm

theorem twoTypesAtThreeQuarters :
    (81:ℚ) * (65/49:ℚ)^3 < (372/100:ℚ)^4 := by norm_num

theorem twoTypesAtNinetyPercent :
    (196:ℚ) * (10/9:ℚ)^9 < (187/100:ℚ)^10 := by norm_num

theorem eightTypesAtNinetyPercent :
    (2025/4:ℚ) * (905/841:ℚ)^9 < (249/125:ℚ)^10 := by norm_num

#print axioms tiltFactor
#print axioms balanceIffMargins
#print axioms twoTypesAtThreeQuarters
#print axioms twoTypesAtNinetyPercent
#print axioms eightTypesAtNinetyPercent

end BlockAdditiveCoreTSP
