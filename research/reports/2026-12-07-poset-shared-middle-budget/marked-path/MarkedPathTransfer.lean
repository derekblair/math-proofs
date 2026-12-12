import Mathlib.Data.Nat.Choose.Basic

namespace MarkedPathTransfer

def W (u j : ℕ) : ℕ := (u + j).choose u

theorem positive (u j : ℕ) : 0 < W u j :=
  Nat.choose_pos (Nat.le_add_right u j)

theorem ratio (u j : ℕ) :
    W (u+1) j * (u+1) = W u j * (u+j+1) := by
  unfold W
  rw [show u+1+j = u+j+1 by omega]
  simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq (u+j) u).symm

theorem adjacent (u x y : ℕ) (hxy : x ≤ y) :
    W u y * W (u+1) x ≤ W u x * W (u+1) y := by
  apply Nat.le_of_mul_le_mul_right (c := u+1)
  · calc
      W u y * W (u+1) x * (u+1) = W u y * (W u x * (u+x+1)) := by
        rw [Nat.mul_assoc, ratio]
      _ ≤ W u y * (W u x * (u+y+1)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = W u x * (W u y * (u+y+1)) := by rw [Nat.mul_left_comm]
      _ = W u x * W (u+1) y * (u+1) := by rw [Nat.mul_assoc, ratio]
  · omega

theorem determinant (u k x y : ℕ) (hxy : x ≤ y) :
    W u y * W (u+k) x ≤ W u x * W (u+k) y := by
  induction k with
  | zero => simp [Nat.mul_comm]
  | succ k ih =>
    change W u y * W (u+k+1) x ≤ W u x * W (u+k+1) y
    apply Nat.le_of_mul_le_mul_right (c := W (u+k) y)
    · calc
        W u y * W (u+k+1) x * W (u+k) y =
            W u y * (W (u+k) y * W (u+k+1) x) := by ac_rfl
        _ ≤ W u y * (W (u+k) x * W (u+k+1) y) :=
          Nat.mul_le_mul_left _ (adjacent (u+k) x y hxy)
        _ = (W u y * W (u+k) x) * W (u+k+1) y := by ac_rfl
        _ ≤ (W u x * W (u+k) y) * W (u+k+1) y :=
          Nat.mul_le_mul_right _ ih
        _ = W u x * W (u+k+1) y * W (u+k) y := by ac_rfl
    · exact positive _ _

/-- Columns are in decreasing u, and rows in decreasing j.
For the leftmost tie convention, the strict preference for the later
column propagates down the selected rows. -/
theorem weighted_preference (u k x y a b : ℕ) (hxy : x ≤ y)
    (h : b * W (u+k) y < a * W u y) :
    b * W (u+k) x < a * W u x := by
  by_contra! hx
  have h2 : a * W u x * W u y ≤ b * W (u+k) x * W u y :=
    Nat.mul_le_mul_right _ hx
  have h3 : b * W (u+k) y * W u x < a * W u y * W u x :=
    Nat.mul_lt_mul_of_pos_right h (positive _ _)
  have h4 : a * W u y * W u x = a * W u x * W u y := by ac_rfl
  have h5 : a * W u x * W u y ≤ b * W (u+k) y * W u x := by
    calc
      a * W u x * W u y ≤ b * W (u+k) x * W u y := h2
      _ = b * (W u y * W (u+k) x) := by ac_rfl
      _ ≤ b * (W u x * W (u+k) y) := Nat.mul_le_mul_left _ (determinant u k x y hxy)
      _ = b * W (u+k) y * W u x := by ac_rfl
  exact (Nat.not_lt_of_ge h5) (h4 ▸ h3)

#print axioms determinant
#print axioms weighted_preference

end MarkedPathTransfer
