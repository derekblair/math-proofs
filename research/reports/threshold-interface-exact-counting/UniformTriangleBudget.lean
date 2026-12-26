import Lean

namespace UniformTriangleBudget

theorem inner_dimension (m s k : Nat) (hs : 0 < s) (hk : k ≤ s) :
    (2*m/s)*k ≤ 2*m := by
  calc
    (2*m/s)*k ≤ (2*m/s)*s := Nat.mul_le_mul_left _ hk
    _ ≤ 2*m := Nat.div_mul_le_self _ _

theorem grouped_boxes (m s c : Nat) (hcs : 2*c ≤ s) :
    (2*m/s)*c ≤ m := by
  have hc : (2*m/s)*(2*c) ≤ 2*m :=
    Nat.le_trans (Nat.mul_le_mul_left _ hcs) (Nat.div_mul_le_self _ _)
  rw [← Nat.mul_assoc, Nat.mul_comm (2*m/s) 2, Nat.mul_assoc] at hc
  omega

theorem ov_coordinate (x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    x+y+z < 3 ↔ ¬(x = 1 ∧ y = 1 ∧ z = 1) := by omega

#print axioms inner_dimension
#print axioms grouped_boxes
#print axioms ov_coordinate
end UniformTriangleBudget
