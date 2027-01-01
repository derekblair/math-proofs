import MathProofs.DyadicRank.MomentJointBid

/-! Use the same answer prefix for all three surveys. Only the
unshifted scores enter the comparison. Raw list lengths cancel. -/
noncomputable section
namespace DyadicRank.MomentJoint
open MomentTrial (Stage Runs Colour bind send sends read width survey)
open MomentWire (answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n M p : ℕ}

def compareBid (n : ℕ) (f : Colour n) (x y z : ℕ) : Stage (Option (Colour n)) :=
  let c := TileController.below (width n) (n+1+y+z) x
  send (if c.1 then some f else none) c.2

def measure (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p)
    (f : Colour n) : Stage (Option (Colour n)) :=
  bind (MomentScout.read o N M w) fun x =>
  bind (MomentScout.read o (part N u f false) M w) fun y =>
  bind (MomentScout.read o (part N u f true) M w) fun z =>
    compareBid n f x y z

theorem measured (o : Order (Fin n)) (N : Input n) (u : Fin n)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Runs (answerBits n M p) (measure o N u M w (colour N u 2)) (choice o N u M w)
      (3*survey N M p+width n) := by
  let f := colour N u 2
  have he := entries N u f
  refine Runs.raise (c := survey N M p + (survey (part N u f false) M p +
    (survey (part N u f true) M p + width n))) ?_ ?_
  · unfold measure
    apply Runs.next (read o N w hm hw hp)
    apply Runs.next (read o (part N u f false) w hm hw hp)
    apply Runs.next (read o (part N u f true) w hm hw hp)
    have hx := MomentTrial.score_lt o N M w
    have hy : MomentScout.score o N M w < 2^width n :=
      hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by unfold width MomentTicket.width; omega))
    have h := TileController.below_spec _ _ _ (bid_lt o N u f M w) hy
    unfold bid at h
    simp only [compareBid,h,decide_eq_true_eq]
    exact sends _ _ _
  · unfold survey
    rw [← Nat.add_assoc _ _ (width n),← Nat.add_assoc _ _ (width n),← Nat.add_mul,
      ← Nat.add_mul,← Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by unfold MomentTrial.base; omega)) _

end DyadicRank.MomentJoint
