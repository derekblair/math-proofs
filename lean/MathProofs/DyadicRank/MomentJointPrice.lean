import MathProofs.DyadicRank.MomentJointRoute

/-! Bound the fixed work by the raw input size times a digit
rate. The two solvers share a single coefficient. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Batch (bits)
open MomentTrial (base survey width)
open MomentWire (answerBits)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p M z : ℕ}

def trialRate (h v p : ℕ) :=
  (MomentPacked.extra h p+6)+(3*MomentScout.rate h v p+MomentTicket.width h)

theorem traffic_le (N : Input n) (u : Fin n) (M p : ℕ) :
    traffic N u M p ≤ base N * trialRate (bits n) (bits M) p := by
  have he : base (puncture N u) ≤ base N := Nat.add_le_add_left (fewer N u) _
  have hn : n+1 ≤ base N := Nat.le_add_right _ _
  have hf := (MomentPacked.fee_le (puncture N u) p).trans (Nat.mul_le_mul_right _ he)
  have hw := Nat.le_mul_of_pos_left (width n) (show 0 < base N by omega)
  refine (Nat.add_le_add (Nat.add_le_add hf (Nat.mul_le_mul_left 6 ((Nat.le_succ n).trans hn)))
    (Nat.add_le_add (le_refl (3*survey N M p)) hw)).trans_eq ?_
  unfold survey trialRate width
  ring

def fixed (N : Input n) (u : Fin n) (M p : ℕ) :=
  3*answerBits n M p+1+MomentPacked.rest N M p+traffic N u M p

def rate (h v p : ℕ) :=
  (MomentDensity.firstRate h v p+trialRate h v p)+
    (MomentFive.jointRate h v p+22*MomentLocal.ioRate h v p)

theorem total_le (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p)
    (hz : coefficient o N u M w ≤ z) :
    fixed N u M p + budget o N u M w ≤ z*rate (bits n) (bits M) p := by
  have hb := (base_le o N u M w).trans hz
  have hh : n+1 ≤ z := (Nat.le_add_right _ _).trans hb
  have hy : answerBits n M p ≤ z*MomentLocal.ioRate (bits n) (bits M) p :=
    (le_max_right _ _).trans ((MomentWire.port_le n M p).trans (MomentLocal.io_le hh _ _ _))
  have hf : 3*answerBits n M p+1+MomentPacked.rest N M p ≤ MomentDensity.fixed N M p :=
    (Nat.add_le_add_left (MomentPacked.rest_le N M p) _).trans (Nat.le_add_right _ _)
  rw [rate,Nat.mul_add z,Nat.mul_add z,Nat.mul_add z (MomentFive.jointRate _ _ _),
    Nat.mul_left_comm z 22]
  exact Nat.add_le_add (Nat.add_le_add
    ((hf.trans (MomentDensity.fixed_le N M p)).trans (Nat.mul_le_mul_right _ hb))
    ((traffic_le N u M p).trans (Nat.mul_le_mul_right _ hb)))
    (Nat.add_le_add (Nat.mul_le_mul_right _ hz) (Nat.mul_le_mul_left _ hy))

end DyadicRank.MomentJoint
