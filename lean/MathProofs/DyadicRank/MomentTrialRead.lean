import MathProofs.DyadicRank.MomentTrialPass

/-! Test closure and liveness on the column just read back.
Two live sides are surveyed in sequence, reusing the same cells. -/
noncomputable section
namespace DyadicRank.MomentTrial
open Batch (bits)
open MomentIsland (part)
open MomentPeel (both)
open MomentWire (answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def quotePair (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (f : Colour n) : Stage ℕ :=
  if both N f then
    bind (MomentScout.read o (part N f false) M w) fun a =>
    bind (MomentScout.read o (part N f true) M w) fun b =>
      send (n+1+a+b) 0
  else MomentScout.read o N M w

def checkBid (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (f : Colour n) : Stage (Bid n) :=
  bind (MomentPeel.switches f) fun g =>
  bind (quotePair o N M w g) fun v => send (g,v) 0

def survey (N : Input n) (M p : ℕ) :=
  base N * MomentScout.rate (bits n) (bits M) p

theorem quote_spec (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (f : Colour n) :
    Runs (answerBits n M p) (quotePair o N M w f) (charge o N M w f) (2*survey N M p) := by
  have he := MomentIsland.entries N f
  rw [quotePair,charge]
  split
  · refine Runs.raise (c := survey (part N f false) M p + (survey (part N f true) M p + 0)) ?_ ?_
    · apply Runs.next (read o (part N f false) w hm hw hp)
      apply Runs.next (read o (part N f true) w hm hw hp)
      exact sends _ _ _
    · unfold survey
      rw [Nat.add_zero,← Nat.add_mul,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold base; omega)
  · exact (read o N w hm hw hp).raise (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

theorem check_spec (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (f : Colour n) :
    Runs (answerBits n M p) (checkBid o N M w f) (f,charge o N M w f)
      (6*n+(2*survey N M p+0)) := by
  unfold checkBid
  apply Runs.next (switches f ((MomentPeel.flags_fit n).trans (MomentPeel.overlay n p hm)))
  apply Runs.next (quote_spec o N w hm hw hp f)
  exact sends _ _ _

end DyadicRank.MomentTrial
