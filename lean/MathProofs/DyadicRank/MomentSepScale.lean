import MathProofs.DyadicRank.MomentSepQuota

/-! At three paths a rank-one erased residual becomes rank at
most three. The first side uses its global row count. -/
noncomputable section
namespace DyadicRank.MomentSep
open MomentShelter (factor)
open Route (Input)
variable {n r : ℕ}

theorem left_price (hn : 1 ≤ n) (hr : 2^27 ≤ r) :
    19*(n+1) + 2*((3*r+2)^2*(n+1)) ≤ n*(6*r^3) := by
  have ha : (3*r+2)^2 ≤ (4*r)^2 := Nat.pow_le_pow_left (by omega) _
  have hb : 1 ≤ r^2 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 19*(2*n)+2*((4*r)^2*(2*n)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (by omega)))
    _ = 38*n+64*n*r^2 := by ring
    _ ≤ 38*n*r^2+64*n*r^2 := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hb) _
    _ = n*(6*r^2*17) := by ring
    _ ≤ n*(6*r^2*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem right_price (o : Order (Fin n)) (hn : 1 ≤ n) (hr : 2^27 ≤ r) :
    2*(2^depth o * factor (2^3-1) 3) ≤ n*r^3 := by
  have hx : 8*factor (2^3-1) 3 ≤ r^3 :=
    (show 8*factor (2^3-1) 3 ≤ (2^27)^3 by decide).trans (Nat.pow_le_pow_left hr _)
  have ht : 2^depth o ≤ 4*n := (MomentShore.tree_rows o).trans (by omega)
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ht)).trans ?_
  exact (show 2*(4*n*factor (2^3-1) 3) = n*(8*factor (2^3-1) 3) by ring).le.trans
    (Nat.mul_le_mul_left _ hx)

theorem scale (o : Order (Fin n)) (N : Input n) (hn : 1 ≤ n) (hr : 2^27 ≤ r)
    (he : n*(7*r^3) ≤ Arena.entries N) :
    allowance o N ((r*3+2)^2*(n+1)) 1 3 ≤ 8*Arena.entries N := by
  have h := Nat.add_le_add (left_price hn hr) (right_price o hn hr)
  rw [show n*(6*r^3)+n*r^3 = n*(7*r^3) by ring] at h
  have ht := h.trans he
  unfold allowance MomentTrial.base
  rw [Nat.mul_comm r 3,show 1+2 = (3:ℕ) by rfl]
  omega

end DyadicRank.MomentSep
