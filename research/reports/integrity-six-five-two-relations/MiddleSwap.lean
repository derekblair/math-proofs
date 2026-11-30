import Mathlib

namespace MiddleSwap
variable {P : Type*} [DecidableEq P]

/-- Exchange two ordered ranks when neither the earlier point's outgoing
constraints nor the later point's incoming constraints block the move. -/
theorem swap_two_sided {R : P → P → Prop} {f : P → ℕ} {u v : P}
    (hirr : ∀ x, ¬ R x x)
    (ext : ∀ x y, R x y → f x < f y)
    (h : f u < f v)
    (later : ∀ y, R u y → f v < f y)
    (earlier : ∀ x, R x v → f x < f u) :
    ∀ x y, R x y → f (Equiv.swap u v x) < f (Equiv.swap u v y) := by
  intro x y xy
  have hxy := ext x y xy
  by_cases hx : x=u
  · subst x
    have hyu : y ≠ u := fun e => hirr u (e ▸ xy)
    have hyv : y ≠ v := fun e => (Nat.lt_irrefl (f v)) (later v (e ▸ xy))
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hyu hyv]
    exact later y xy
  · by_cases hxv : x=v
    · subst x
      have hyu : y ≠ u := fun e => (Nat.lt_asymm h) (ext v u (e ▸ xy))
      have hyv : y ≠ v := fun e => hirr v (e ▸ xy)
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hyu hyv]
      exact h.trans hxy
    · rw [Equiv.swap_apply_of_ne_of_ne hx hxv]
      by_cases hy : y=u
      · subst y
        rw [Equiv.swap_apply_left]
        exact hxy.trans h
      · by_cases hyv : y=v
        · subst y
          rw [Equiv.swap_apply_right]
          exact earlier x xy
        · rwa [Equiv.swap_apply_of_ne_of_ne hy hyv]

/-- Direct expansion of a product of two bounded middle-interval
widths, separating the exact signs used by the chamber evaluator. -/
theorem two_intervals (a b c d : ℤ) :
    (b-a)*(d-c) = b*d+a*c-(a*d+b*c) := by ring

theorem extend_small (l u center maxcenter : ℕ)
    (h : l+u ≤ 17) (hm : center ≤ maxcenter) :
    5+l+u+center ≤ 22+maxcenter ∧ min l u ≤ 8 := by omega

#print axioms swap_two_sided
#print axioms two_intervals
#print axioms extend_small
end MiddleSwap
