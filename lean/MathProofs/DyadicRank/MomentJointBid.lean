import MathProofs.DyadicRank.MomentJointFindThreshold
import MathProofs.DyadicRank.MomentPackedRank

/-! On a universal row the ordinary component selector is the
unsplit writer. Offer one further bid at threshold two after
removing that row and its column. The original wins a tie. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Batch (bits)
open MomentScout (score)
open MomentTrial (base width Colour)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p M : ℕ}

def bid (o : Order (Fin n)) (N : Input n) (u : Fin n) (f : Colour n) (M : ℕ) (w : Rows n p) :=
  n+1+score o (part N u f false) M w + score o (part N u f true) M w

theorem bid_eq (o : Order (Fin n)) (N : Input n) (u : Fin n) (f : Colour n) (M : ℕ) (w : Rows n p) :
    base N + bid o N u f M w = units o N u f M w := by
  have he := entries N u f
  simp only [units,MomentScout.units_eq,base,bid]
  omega

theorem bid_lt (o : Order (Fin n)) (N : Input n) (u : Fin n) (f : Colour n) (M : ℕ) (w : Rows n p) :
    bid o N u f M w < 2^width n := by
  have hn : n < 2^(3*bits n) := (Batch.lt_two_pow n).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hl := MomentTrial.score_lt o (part N u f false) M w
  have hr := MomentTrial.score_lt o (part N u f true) M w
  rw [width,MomentTicket.width,pow_add,show (2:ℕ)^2 = 4 by decide,bid]
  omega

def choice (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p) :=
  let f := colour N u 2
  if bid o N u f M w < score o N M w then some f else none

def coefficient (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p) :=
  min (MomentFive.units o N M w) (units o N u (colour N u 2) M w)

theorem coefficient_eq (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p) :
    coefficient o N u M w =
      match choice o N u M w with
      | some f => units o N u f M w
      | none => MomentFive.units o N M w := by
  by_cases h : bid o N u (colour N u 2) M w < score o N M w
  · simp only [choice,ite_eq_left h,coefficient,← bid_eq,MomentScout.units_eq,base]
    exact min_eq_right (Nat.add_le_add_left h.le _)
  · simp only [choice,ite_eq_right h,coefficient,← bid_eq,MomentScout.units_eq,base]
    exact min_eq_left (Nat.add_le_add_left (le_of_not_gt h) _)

theorem base_le (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p) :
    base N ≤ coefficient o N u M w := by
  rw [coefficient,← bid_eq,MomentScout.units_eq]
  exact le_min (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end DyadicRank.MomentJoint
