import Lean

namespace BalancedNine.M25

/-- At a singleton direction the two normalized opposite Walsh
coefficients are 1 or -3. The fibre at zero is odd. -/
theorem singletonTwo (a b : Int)
    (h0 : a + b = 1 ∨ a + b = -3)
    (h1 : a - b = 1 ∨ a - b = -3) :
    (a = 1 ∧ b = 0) ∨ (a = -3 ∧ b = 0) ∨
      (a = -1 ∧ (b = 2 ∨ b = -2)) := by
  omega

/-- Four-fibre version. Normalization forces the zero fibre to be odd;
other frequencies are 1 or -3 independently before inversion. -/
theorem singletonFour (a b c d : Int)
    (odd : a % 2 = 1)
    (h0 : a + b + c + d = 1 ∨ a + b + c + d = -3)
    (h1 : a - b + c - d = 1 ∨ a - b + c - d = -3)
    (h2 : a + b - c - d = 1 ∨ a + b - c - d = -3)
    (h3 : a - b - c + d = 1 ∨ a - b - c + d = -3) :
    ((a = 1 ∨ a = -3) ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
    (a = -1 ∧
      (((b = 2 ∨ b = -2) ∧ c = 0 ∧ d = 0) ∨
       (b = 0 ∧ (c = 2 ∨ c = -2) ∧ d = 0) ∨
       (b = 0 ∧ c = 0 ∧ (d = 2 ∨ d = -2)))) := by
  rcases h0 with h0 | h0 <;>
    rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> omega

theorem singletonPalette (x : Int) (lo : -3 ≤ x) (hi : x ≤ 3)
    (cong : x % 4 = 1) : x = 1 ∨ x = -3 := by
  omega

/-- Maximum of absolute plus and minus equals an l1 constraint,
represented here without any ordering assumptions on the signs. -/
theorem twoFibreMax (a b t : Int)
    (u : -t ≤ a + b ∧ a + b ≤ t)
    (v : -t ≤ a - b ∧ a - b ≤ t) :
    ((if a < 0 then -a else a) + (if b < 0 then -b else b)) ≤ t := by
  split <;> split <;> omega

#print axioms singletonTwo
#print axioms singletonFour
#print axioms singletonPalette
#print axioms twoFibreMax
end BalancedNine.M25
