import MathProofs.DyadicRank.MomentChoiceKey

/-! Factor both route charges against a common count z. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Batch (bits)
open MomentLocal (root stretch ioRate combined)
open MomentTail (arcPrice vertexPrice oncePrice walkPrice)
open Route (Input)
open Sieve.Pinned (walks)
variable {n p z : ℕ}

def walkRate (h u p : ℕ) :=
  arcPrice h + vertexPrice h u p + oncePrice h u p + walkPrice h u p + (ioRate h u p * 12+1)

theorem walk_bound (N : Input n) (M : ℕ) (hp : 0 < p) (hn : n+1 ≤ z)
    (he : Arena.entries N ≤ z) (hw : walks N ≤ z) :
    MomentTail.charge N M p + (12*MomentWire.port n M p+1) ≤
      z*walkRate (bits n) (bits M) p := by
  have h := MomentTail.charge_bound N M hp
  rw [MomentTail.base_rows] at h
  have hy := (MomentWire.port_le n M p).trans (MomentLocal.io_le hn _ _ _)
  have hz : 1 ≤ z := by omega
  have hi : 12*MomentWire.port n M p+1 ≤ z*(ioRate (bits n) (bits M) p*12+1) :=
    (Nat.add_le_add (Nat.mul_le_mul_left 12 hy) hz).trans_eq (by ring)
  rw [walkRate,Nat.mul_add z,Nat.mul_add z,Nat.mul_add z,Nat.mul_add z]
  exact Nat.add_le_add (h.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right _ he) (Nat.mul_le_mul_right _ (by omega)))
      (Nat.le_mul_of_pos_left _ hz)) (Nat.mul_le_mul_right _ hw))) hi

def keyRate (h u p : ℕ) :=
  stretch h p * combined h (h+1+keyDigits h p) u p

theorem stretch_pos (h p : ℕ) : 1 ≤ stretch h p := by
  unfold stretch MomentLocal.growth MomentTrace.scale
  change 0 < _
  positivity

theorem key_bound_price (o : Order (Fin n)) (N : Input n) (M : ℕ)
    (h : root o N p ≤ walks N) (he : Arena.entries N ≤ z) (hr : n+1+root o N p ≤ z) :
    MomentWire.price n (Arena.entries N) (bits n) (perRow n p (root o N p)) (bits M) p ≤
      z*keyRate (bits n) (bits M) p := by
  have hz := Nat.le_mul_of_pos_right z (stretch_pos (bits n) p)
  have hg := (perRow_le n p (root o N p)).trans (Nat.mul_le_mul_right _ hr)
  have hd := perRow_digits N h p
  refine (MomentLocal.linear ((show n+1 ≤ z by omega).trans hz)
    (he.trans hz) hg (bits n) (bits M) p).trans ?_
  exact (Nat.mul_le_mul_left _ (MomentLocal.combined_mono _ _ _
    (Nat.add_le_add_left hd (bits n+1)))).trans_eq (Nat.mul_assoc _ _ _)

end DyadicRank.MomentChoice
