import Lean

namespace CutTwelvePins

-- In a fold with opposite phase signs, a centered zero cannot carry
-- a nonzero correction. The fold orientation is absorbed into eps.
theorem oppositePhaseNoCollapsedCorrection (eps e₁ e₂ : Int)
    (he : eps = 1 ∨ eps = -1)
    (hz : eps * e₁ + (-eps) * e₂ = 0) :
    (if e₁ = 1 then eps else 0) + (if e₂ = 1 then -eps else 0) = 0 := by
  have hh : e₁ = e₂ := by
    rcases he with h | h <;> simp [h] at hz <;> omega
  rw [hh]
  split <;> simp_all

#print axioms oppositePhaseNoCollapsedCorrection
end CutTwelvePins
