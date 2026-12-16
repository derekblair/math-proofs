import Std

/-!
A finite, exact classification of the exterior-slot diamond templates.
After reflecting all labels if necessary, the center is low, the terminals
are m+x and m+y, and p and q are the old shifted endpoint labels, with p < q.
The six noncentral edge differences have offsets in 1,...,6 above m.
All quantities are natural offsets at most 6; the hypotheses make each
subtraction in the six edge offsets exact.
-/

namespace DiamondExterior
set_option maxHeartbeats 0

theorem classify
    (s a b x y p q : Nat)
    (hs : s ≤ 6) (hab : a < b ∧ b < s)
    (hxy : s < x ∧ x ≤ 6 ∧ s < y ∧ y ≤ 6)
    (hpq : s ≤ p ∧ p < q ∧ p < x ∧ q < y)
    (hd : b - a = q - p)
    (hneq :
      x-a ≠ x-b ∧ x-a ≠ y-a ∧ x-a ≠ y-b ∧ x-a ≠ x-p ∧ x-a ≠ y-q ∧
      x-b ≠ y-a ∧ x-b ≠ y-b ∧ x-b ≠ x-p ∧ x-b ≠ y-q ∧
      y-a ≠ y-b ∧ y-a ≠ x-p ∧ y-a ≠ y-q ∧
      y-b ≠ x-p ∧ y-b ≠ y-q ∧ x-p ≠ y-q) :
    (s = 3 ∧ a = 0 ∧ b = 1 ∧ x = 4 ∧ y = 6 ∧ p = 3 ∧ q = 4) ∨
    (s = 3 ∧ a = 0 ∧ b = 2 ∧ x = 5 ∧ y = 6 ∧ p = 3 ∧ q = 5) ∨
    (s = 2 ∧ a = 0 ∧ b = 1 ∧ x = 4 ∧ y = 6 ∧ p = 3 ∧ q = 4) := by
  have hs' : s = 2 ∨ s = 3 ∨ s = 4 := by omega
  obtain ⟨hab', hbs⟩ := hab
  obtain ⟨hsx, hx, hsy, hy⟩ := hxy
  obtain ⟨hsp, hpq', hpx, hqy⟩ := hpq
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := hneq
  rcases hs' with hs' | hs' | hs' <;> subst s
  all_goals
    have hx' : x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
    have hy' : y = 4 ∨ y = 5 ∨ y = 6 := by omega
    rcases hx' with hx' | hx' | hx' | hx' <;> subst x <;>
      rcases hy' with hy' | hy' | hy' <;> subst y <;> omega

#print axioms classify
end DiamondExterior
