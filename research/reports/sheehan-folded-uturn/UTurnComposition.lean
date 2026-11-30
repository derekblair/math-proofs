import Mathlib

namespace FoldedUTurn

structure Signature (R : Type*) where
  through : R
  outer : R
  inner : R
  double : R
  deriving DecidableEq

def glue {R : Type*} [Semiring R] (a b : Signature R) : Signature R :=
  ⟨a.through*b.through, a.through*b.outer, a.inner*b.through,
    a.double*b.through+a.through*b.double+a.outer*b.inner⟩

/-- The four-component interface loses no information when grouping through
multiple separators. Graph interpretation is proved in the written report. -/
theorem glue_assoc {R : Type*} [CommSemiring R] (a b c : Signature R) :
    glue (glue a b) c=glue a (glue b c) := by
  cases a; cases b; cases c
  simp only [glue,Signature.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem double_positive (a b : Signature ℕ)
    (ha : 0<a.through) (hb : 0<b.through) :
    0<(glue a b).double ↔
      0<a.double ∨ 0<b.double ∨ (0<a.outer ∧ 0<b.inner) := by
  constructor
  · intro pos
    by_cases h₁ : 0<a.double
    · exact Or.inl h₁
    by_cases h₂ : 0<b.double
    · exact Or.inr (Or.inl h₂)
    have h0₁ := Nat.eq_zero_of_not_pos h₁
    have h0₂ := Nat.eq_zero_of_not_pos h₂
    simpa [glue,h0₁,h0₂,Nat.pos_iff_ne_zero,mul_ne_zero_iff] using pos
  · rintro (h₁ | h₂ | ⟨h₃,h₄⟩)
    · have h := Nat.mul_pos h₁ hb
      change 0 < a.double*b.through+a.through*b.double+a.outer*b.inner
      omega
    · have h := Nat.mul_pos ha h₂
      change 0 < a.double*b.through+a.through*b.double+a.outer*b.inner
      omega
    · have h := Nat.mul_pos h₃ h₄
      change 0 < a.double*b.through+a.through*b.double+a.outer*b.inner
      omega

#print axioms glue_assoc
#print axioms double_positive
end FoldedUTurn
