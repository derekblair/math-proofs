import MathProofs.DyadicRank.MomentResidentSurvey

/-! The saved rows and the current row together fit in the answer.
At order zero the threshold and every image width vanish. -/
noncomputable section
namespace DyadicRank.MomentResident
open Batch (bits)
open MomentWire (answerBits)
open MomentTwin (counted)
open Route (Input)
variable {n M p : ℕ}

theorem overlay (o : Order (Fin n)) (G : Input n) (hm : 1 ≤ M) (hp : 0 < p) :
    space o G p ≤ answerBits n M p := by
  rw [space,block,counted,span]
  by_cases hn : n = 0
  · have hz : bits (Sieve.Pinned.walks G) = 0 := Nat.eq_zero_of_le_zero
      ((MomentChoice.walks_digits G).trans_eq (by rw [hn]; decide))
    simp only [hz,Nat.mul_zero,Nat.zero_le]
  have hd := MomentPost.depth_bound o
  have hx : depth o+1 ≤ n := by omega
  rw [← Nat.mul_assoc,Nat.mul_comm (depth o+1)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hx)
    ((MomentPost.digits_le G hm hp).trans (Nat.le_succ _))

def width (h p : ℕ) := (2+p)*(3*h)

theorem block_le (G : Input n) (p : ℕ) : block G p ≤ width (bits n) p := by
  rw [block,counted,span]
  exact Nat.mul_le_mul_left _ (MomentChoice.walks_digits G)

theorem space_le (o : Order (Fin n)) (G : Input n) (p : ℕ) :
    space o G p ≤ (bits n+1)*width (bits n) p :=
  Nat.mul_le_mul (Nat.succ_le_succ (MomentLevel.level_le o)) (block_le G p)

def rate (h p : ℕ) :=
  3*((h+1)*width h p)+1 + (6*width h p + 2*(14*width h p))

theorem traffic (o : Order (Fin n)) (G : Input n) (p z : ℕ) (hz : n+1 ≤ z) :
    3*space o G p+1 + (6*block G p + (2^depth o-1)*(14*block G p)) ≤ z*rate (bits n) p := by
  have ht : 2^depth o-1 ≤ z*2 :=
    (Nat.sub_le _ _).trans ((MomentShore.tree_rows o).trans (Nat.mul_le_mul_right _ hz))
  have hp : 0 < z := by omega
  have hb := block_le G p
  rw [rate,Nat.mul_add z,Nat.mul_add z (6*width (bits n) p),← Nat.mul_assoc z 2]
  exact Nat.add_le_add
    ((Nat.succ_le_succ (Nat.mul_le_mul_left 3 (space_le o G p))).trans (Nat.le_mul_of_pos_left _ hp))
    (Nat.add_le_add ((Nat.mul_le_mul_left 6 hb).trans (Nat.le_mul_of_pos_left _ hp))
      (Nat.mul_le_mul ht (Nat.mul_le_mul_left _ hb)))

end DyadicRank.MomentResident
