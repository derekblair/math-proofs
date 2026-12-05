import Mathlib

namespace FranklFifthMoment

/-- If there is at most one line through a pair, varying its third point
cannot produce a noncollinear set unless one triple is already active. -/
theorem containedInSameLine {α : Type*} (L : Set α → Prop)
    {S A : Set α} {p q : α} (hp : p ∈ A) (hq : q ∈ A)
    (hu : ∀ B, L B → p ∈ B → q ∈ B → B = A)
    (hc : ∀ r ∈ S, r ≠ p → r ≠ q → ∃ B, L B ∧ p ∈ B ∧ q ∈ B ∧ r ∈ B) :
    S ⊆ A := by
  intro r hr
  by_cases h₁ : r = p
  · simpa [h₁] using hp
  by_cases h₂ : r = q
  · simpa [h₂] using hq
  obtain ⟨B, hB, hBp, hBq, hBr⟩ := hc r hr h₁ h₂
  rwa [hu B hB hBp hBq] at hBr

/-- Absorb the adaptive-cutoff term after replacing the fourth by the fifth moment. -/
theorem absorbCutoff {t c n a : ℝ} (ht : 0 ≤ t) (ha : a ≤ 1/2)
    (h : t ≤ c*n+a*t) : t ≤ 2*c*n := by
  have h' := mul_le_mul_of_nonneg_right ha ht
  linarith

#print axioms containedInSameLine
#print axioms absorbCutoff

end FranklFifthMoment
