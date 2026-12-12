import Mathlib

open scoped BigOperators

namespace PrimePowerWindow

/-- The factorial scaling gives integral coefficients even for
normalization columns with height strictly greater than one. -/
theorem can_scale {ι : Type*} [Fintype ι] (h u : ι → ℕ)
    (pos : ∀ j, 1 ≤ h j) {m : ℕ} (eq : ∑ j, h j*u j = m) :
    (∏ j, (u j).factorial) ∣ m.factorial := by
  have small : (∑ j, u j) ≤ m := by
    rw [← eq]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa using Nat.mul_le_mul_right (u j) (pos j)
  exact (Nat.prod_factorial_dvd_factorial_sum Finset.univ u).trans
    (Nat.factorial_dvd_factorial small)

/-- The denominator exponent 2a suffices for all primes, including 2. -/
theorem window_bound (p a : ℕ) (hp : 2 ≤ p) {s : ℕ} (hs : s < a) :
    (2*a+p-1)/p+s ≤ 2*a := by
  have hp0 : 0 < p := by omega
  have mul : 2*a ≤ p*a := Nat.mul_le_mul_right a hp
  have strict : 2*a+p-1 < (a+1)*p := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a p]
    omega
  have small := (Nat.div_lt_iff_lt_mul hp0).mpr strict
  omega

/-- Cartier selection divides the degree bound by p before
multiplication by the complementary power of the denominator. -/
theorem degree_bound (p a l D u r : ℕ) (hp : 0 < p)
    (h : p*u+r ≤ p*a*D) (ha : a ≤ l) :
    u+(l-a)*D ≤ l*D := by
  have t : u ≤ a*D := by
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_lt_mul_of_pos_left bad hp
    rw [← Nat.mul_assoc] at this
    omega
  calc
    u+(l-a)*D ≤ a*D+(l-a)*D := Nat.add_le_add_right t _
    _ = l*D := by rw [← Nat.add_mul, Nat.add_sub_of_le ha]

#print axioms can_scale
#print axioms window_bound
#print axioms degree_bound
end PrimePowerWindow
