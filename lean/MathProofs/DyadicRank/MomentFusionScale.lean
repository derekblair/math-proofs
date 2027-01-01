import MathProofs.DyadicRank.MomentFusionRank

/-! Numerical separation for disjoint crossing blocks with a matching
in the unused part of each shore. The host counts are hypotheses. -/
namespace DyadicRank.MomentFusion
open MomentLocal (quota)
variable {r p n e m H : ℕ}

theorem scale_gap (hr : 1 ≤ r) (hp : 3 ≤ p) (hn : 1 ≤ n) (he : e ≤ 2*n*m)
    (hm : m = (2*r+1)^p) (hl : n ≤ 2^H) (hu : 2^H ≤ 4*n) :
    r*quota n e r p < 2^H*(2*r+1)^(2+p) ∧
      2^H*(2*r+1)^(2+p) < 2*n*m*m := by
  have ht : MomentGrid.rankScale r p ≤ m := (MomentObstruction.scale_le hr p).trans
    ((Nat.pow_le_pow_left (show r ≤ 2*r+1 by omega) p).trans_eq hm.symm)
  have hm' : 0 < m := by rw [hm]; exact pow_pos (Nat.succ_pos (2*r)) p
  have hnm := Nat.mul_pos hn hm'
  rw [pow_add,← hm]
  constructor
  · have hq : r*(2*r+2) < (2*r+1)^2 := by
      rw [show (2*r+1)^2 = r*(2*r+2)+(2*r*r+2*r+1) by ring]
      omega
    calc
      _ ≤ r*(2*n*m*r+2*n*m) := Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right r he) (Nat.mul_le_mul (by omega) ht))
      _ = n*m*(r*(2*r+2)) := by ring
      _ < n*m*(2*r+1)^2 := Nat.mul_lt_mul_of_pos_left hq hnm
      _ = n*((2*r+1)^2*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  · have hb : (2*r+1)^2*3 ≤ m := by
      rw [hm]
      refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos (2*r)) hp)
      rw [pow_succ (2*r+1) 2]
      exact Nat.mul_le_mul_left _ (by omega)
    have hs : 4*(2*r+1)^2 < 2*m := by omega
    calc
      _ ≤ 4*n*((2*r+1)^2*m) := Nat.mul_le_mul_right _ hu
      _ = n*m*(4*(2*r+1)^2) := by ring
      _ < n*m*(2*m) := Nat.mul_lt_mul_of_pos_left hs hnm
      _ = _ := by ring

end DyadicRank.MomentFusion
