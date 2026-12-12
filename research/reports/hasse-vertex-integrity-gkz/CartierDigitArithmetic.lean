import Mathlib

namespace CartierDigitArithmetic

/-- In a coefficient convolution, subtracting a p-fold expanded exponent
preserves the digit and subtracts only from the quotient. -/
theorem split_expanded_sum (p h u r n : ℕ)
    (hp : 0 < p) (hr : r < p) (eq : p*h + n = p*u + r) :
    n % p = r ∧ h + n / p = u := by
  constructor
  · have hm := congrArg (fun x : ℕ ↦ x % p) eq
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hr] using hm
  · have hm := congrArg (fun x : ℕ ↦ x / p) eq
    simpa [Nat.mul_add_div hp, Nat.div_eq_of_lt hr] using hm

/-- A selected monomial of a numerator after Cartier extraction cannot
exceed the fixed numerator-degree bound. -/
theorem post_section_degree (p D a r : ℕ) (hp : 0 < p)
    (h : p*a+r ≤ p*D) : a ≤ D := by
  by_contra! hbad
  have := Nat.mul_lt_mul_of_pos_left hbad hp
  omega

#print axioms split_expanded_sum
#print axioms post_section_degree
end CartierDigitArithmetic
