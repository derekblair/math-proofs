import Mathlib

namespace CayleyCarry

/-- The fixed carry window is closed under every legal digit choice. -/
theorem bounded {p weight cur digit out bound : ℕ}
    (hp : 0 < p) (hc : cur ≤ bound) (hw : weight ≤ (p - 1) * bound)
    (h : cur + weight = digit + p * out) :
    out ≤ bound := by
  have h₁ : (p - 1) + 1 = p := by omega
  have h₂ : (p - 1) * bound + bound = p * bound := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, h₁]
  have ht : p * out ≤ p * bound := by omega
  exact Nat.le_of_mul_le_mul_left ht hp

/-- No exponent of a column from a group can exceed that group's digit. -/
theorem p_unit_argument {p block k groups : ℕ}
    (hk : 0 < k) (hgroup : groups < p) (h : block * k ≤ groups) :
    block < p := by
  have hm : block * 1 ≤ block * k := Nat.mul_le_mul_left _ hk
  simpa using (hm.trans h).trans_lt hgroup

/-- Modulo-p equality and the carry agree with the ordinary radix split. -/
theorem unique_digit {p cur weight digit out : ℕ}
    (hd : digit < p) (h : cur + weight = digit + p * out) :
    (cur + weight) % p = digit ∧ (cur + weight) / p = out := by
  rw [h]
  constructor
  · simp [Nat.mod_eq_of_lt hd]
  · rw [Nat.add_mul_div_left _ _ (by omega : 0 < p), Nat.div_eq_of_lt hd, zero_add]

#print axioms bounded
#print axioms p_unit_argument
#print axioms unique_digit
end CayleyCarry
