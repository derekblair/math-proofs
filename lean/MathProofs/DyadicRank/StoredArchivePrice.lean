import MathProofs.DyadicRank.StoredArchiveEntry

/-! The copies cost at most two probes per output bit. Absorb
them into the per-prime bound for either host. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Project (scale)
variable {r : ℕ}

theorem reserve_le (s : Shape) (hr : 1 ≤ r) : reserve r s.n s.e ≤ 3*scale s r := by
  have hx := Nat.le_mul_of_pos_left s.n hr
  have he := Nat.le_mul_of_pos_left s.e hr
  have hy := Nat.mul_le_mul (Nat.le_succ s.n) (Nat.le_self_pow (by decide : 2 ≠ 0) r)
  rw [Nat.mul_comm s.n r] at hy
  change r*s.n ≤ (s.n+1)*r^2 at hy
  rw [reserve,Nat.add_mul,scale]
  omega

theorem Plan.capacity_le (p : Plan) (hr : 1 ≤ r) :
    p.capacity r ≤ 3*scale p.shape r*p.shape.logSize := by
  have hh : p.depth ≤ p.shape.logSize :=
    (Nat.le_add_right _ 2).trans p.shape.data_le.2.2.2
  exact (Nat.mul_le_mul hh (reserve_le p.shape hr)).trans_eq (Nat.mul_comm ..)

theorem Plan.charge_le (p : Plan) (hr : 1 ≤ r) :
    p.charge r ≤ 231*p.w*scale p.shape r*p.shape.logSize^3 := by
  have hl : p.shape.logSize ≤ p.shape.logSize^3 := Nat.le_self_pow (by decide) _
  have hc := (p.capacity_le hr).trans (Nat.mul_le_mul_left _ hl)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left (2*p.w) hc)
    (225*p.w*scale p.shape r*p.shape.logSize^3)).trans_eq (by ring)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
