import Mathlib
namespace FoldFactor
def mul (u v : ℕ × ℕ) : ℕ × ℕ :=
  (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1)
theorem assoc (u v w : ℕ × ℕ) :
    mul (mul u v) w = mul u (mul v w) := by
  apply Prod.ext <;> simp [mul] <;> ring
theorem mul_one (u : ℕ × ℕ) : mul u (1,0) = u := by simp [mul]
theorem one_mul (u : ℕ × ℕ) : mul (1,0) u = u := by simp [mul]
theorem original_alt (u v : ℕ × ℕ) :
    1 < (mul (u.1+1,u.2) (v.1+1,v.2)).1 ↔
      0 < u.1 ∨ 0 < v.1 ∨ (0 < u.2 ∧ 0 < v.2) := by
  simp only [mul]
  rw [show (u.1+1)*(v.1+1) = u.1*v.1+u.1+v.1+1 by ring]
  by_cases hu : u.1 = 0 <;> by_cases hv : v.1 = 0
  · simp [hu, hv, Nat.add_comm]
  · omega
  · omega
  omega
#print axioms assoc
#print axioms original_alt
end FoldFactor
