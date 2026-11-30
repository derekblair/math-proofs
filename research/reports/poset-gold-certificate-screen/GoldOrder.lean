import Mathlib.Tactic

namespace GoldOrder

/-- Worst normalized first-plus-second surviving count. Atoms are
both minor, first minor only, second minor only, neither minor. -/
def cost (a b c d : ℚ) : ℚ :=
  max (a+b+max a b) (c+d+max c d)

theorem larger_minor_first (a b c d : ℚ)
    (hs : a+b+c+d=1) (h : b≤c) (hm : a+c≤1/2) :
    cost a c b d ≤ cost a b c d := by
  have h0 : a ≤ d := by linarith
  have h1 : a+c ≤ c+d := by linarith
  have h2 : max a c ≤ max c d :=
    max_le (le_trans h0 (le_max_right _ _)) (le_max_left _ _)
  have h3 : max b d ≤ max c d :=
    max_le (le_trans h (le_max_left _ _)) (le_max_right _ _)
  have h4 : b+d ≤ c+d := add_le_add_left h d
  unfold cost
  exact max_le (le_trans (add_le_add h1 h2) (le_max_right _ _))
    (le_trans (add_le_add h4 h3) (le_max_right _ _))

theorem larger_first_test (a b c d : ℚ) (hs : a+b+c+d=1)
    (ha : 0≤a) (hc : 0≤c) (h : b≤c) (hm : a+c≤1/2) :
    cost a c b d ≤ 1 ↔ d ≤ a+c := by
  constructor
  · intro w
    have q : b+d+d ≤ 1 :=
      le_trans (add_le_add_right (le_max_right b d) _) (le_trans (le_max_right _ _) w)
    linarith
  · intro w
    have p : max a c ≤ a+c := max_le (by linarith) (by linarith)
    have u : a+c+max a c ≤ 1 := by linarith
    have v : max b d ≤ a+c := max_le (by linarith) w
    have t : b+d+max b d ≤ 1 := by linarith
    exact max_le u t

#print axioms larger_minor_first
#print axioms larger_first_test

end GoldOrder
