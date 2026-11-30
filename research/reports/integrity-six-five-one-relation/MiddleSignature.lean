import Mathlib

namespace MiddleSignature
variable {P : Type*} [DecidableEq P]

/-- Nonadjacent middle outsiders with the same strict upper and lower
neighborhoods may exchange ranks without changing any precedence. -/
theorem twin_exchange (R : P → P → Prop) (f : P → ℕ) (a b : P)
    (hirr : ∀ x, ¬ R x x)
    (before : ∀ x, R x a ↔ R x b)
    (after : ∀ x, R a x ↔ R b x)
    (ext : ∀ x y, R x y → f x < f y) :
    ∀ x y, R x y → f (Equiv.swap a b x) < f (Equiv.swap a b y) := by
  have hab : ¬ R a b := fun h => hirr a ((before a).mpr h)
  have hba : ¬ R b a := fun h => hirr b ((before b).mp h)
  intro x y h
  by_cases hxa : x = a
  · subst x
    have hya : y ≠ a := fun e => hirr a (e ▸ h)
    have hyb : y ≠ b := fun e => hab (e ▸ h)
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hya hyb]
    exact ext b y ((after y).mp h)
  · by_cases hxb : x = b
    · subst x
      have hya : y ≠ a := fun e => hba (e ▸ h)
      have hyb : y ≠ b := fun e => hirr b (e ▸ h)
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact ext a y ((after y).mpr h)
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      by_cases hya : y = a
      · subst y
        rw [Equiv.swap_apply_left]
        exact ext x b ((before x).mp h)
      · by_cases hyb : y = b
        · subst y
          rw [Equiv.swap_apply_right]
          exact ext x a ((before x).mpr h)
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
          exact ext x y h

/-- The interval factor for one middle outsider is the difference of its
two endpoint monomials, at a common exact scale. -/
theorem interval_weight (F : Type*) [DecidableEq F] (S : Finset F)
    (w lo hi : F → ℤ) :
    (∑ i ∈ S, w i * (hi i-lo i)) =
    (∑ i ∈ S, w i*hi i) - (∑ i ∈ S, w i*lo i) := by
  simp only [mul_sub,Finset.sum_sub_distrib]

theorem center_order_bound (l u mid : ℕ) (h : l+u≤17) (hm : mid≤1) :
    5+l+u+mid≤23 ∧ min l u≤8 ∧ 5+mid≤6 := by omega

#print axioms twin_exchange
#print axioms interval_weight
#print axioms center_order_bound
end MiddleSignature
