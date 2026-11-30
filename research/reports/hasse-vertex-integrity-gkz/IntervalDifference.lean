import Mathlib

namespace IntervalDifference

/-- Integral difference constraints on any two prefix potentials
survive simultaneously flooring all potentials. -/
theorem floor_difference {a b : ℝ} {L U : ℤ}
    (lower : a+(L:ℝ)≤b) (upper : b≤a+(U:ℝ)) :
    L≤⌊b⌋-⌊a⌋ ∧ ⌊b⌋-⌊a⌋≤U := by
  have hlo := Int.floor_mono lower
  have hhi := Int.floor_mono upper
  simp only [Int.floor_add_intCast] at hlo hhi
  omega

#print axioms floor_difference
end IntervalDifference
