import MathProofs.DyadicRank.MomentQuery

/-! Scale the actual comparison width as well as the strip lengths.
In this comparison the second schedule is a numerical reference only. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier

theorem width_scale (d r k : ℕ) : width d r k = width d 1 k * r := by
  unfold width
  ring

/-- Each extra copy of the bit field at least doubles the range. -/
theorem size_scale (u r : ℕ) (hu : 1 ≤ u) (hr : 1 ≤ r) :
    (u*r).size ≤ u.size*r := by
  apply Nat.size_le.mpr
  rw [pow_mul]
  have h := Nat.lt_size_self u
  have hp : 2 ≤ 2^u.size := by omega
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      rw [Nat.mul_one,pow_one]
      exact h
    have ht := ih (by omega)
    have hg := Nat.le_mul_of_pos_right u (show 0 < m by omega)
    rw [Nat.mul_succ,pow_succ]
    exact lt_of_lt_of_le (show u*m+u < (2^u.size)^m*2 by omega)
      (Nat.mul_le_mul_left _ hp)

theorem selectFee_scale (n d r k j : ℕ) (hr : 1 ≤ r) :
    selectFee n (width d r k) j ≤ r^2 * selectFee n (width d 1 k) j := by
  let L := selectWidth n (width d 1 k) j
  have hl : selectWidth n (width d r k) j ≤ L*r := by
    rw [width_scale d r k]
    have hu : 1 ≤ width d 1 k := Nat.le_add_right _ _
    refine (Nat.add_le_add (Nat.le_mul_of_pos_right n.size hr)
      (Nat.mul_le_mul_right (j+1) (size_scale _ _ hu hr))).trans_eq ?_
    dsimp only [L,selectWidth]
    ring
  have hs := hl.trans (Nat.mul_le_mul_left L
    (show r ≤ r^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hr))
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl) hl
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left j hs)
    (Nat.mul_le_mul_left (j/2) ht)) hs) hs).trans_eq ?_
  dsimp only [selectFee,L]
  ring

end DyadicRank.MomentGrid
