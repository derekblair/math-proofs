import MathProofs.DyadicRank.MomentPeelLive
import MathProofs.DyadicRank.MomentDuoPrefix

/-! Neither ranks nor colours are inputs to the new writer.
These quantities specify its request, its write boundary and the
coefficient for its logical charges on every tape. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentIsland (part Closed)
open MomentDuo (capacity pair)
open MomentChoice (Reply)
open MomentWire (Cells answerBits)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ}

def side (N : Input n) := part N (colour N)

def splitCost (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (f : Fin n → Bool) :=
  MomentFive.units o (part N f false) M w + MomentFive.units o (part N f true) M w

def units (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  if both N (colour N) then splitCost o N M w (colour N) else MomentFive.units o N M w

def request (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  if both N (colour N) then
    capacity (MomentFive.request o (side N false) M w) (MomentFive.request o (side N true) M w)
      (answerBits n M p)
  else MomentFive.request o N M w

def boundary (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  if both N (colour N) then
    MomentSplice.edge (MomentFive.boundary o (side N false) M w)
      (MomentFive.boundary o (side N true) M w) (answerBits n M p)
  else MomentFive.boundary o N M w

def route (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (f : Fin n → Bool)
    (s : Cells) : Reply n M p :=
  if both N f then
    pair f (MomentFive.run o (part N f false) M w s) (MomentFive.run o (part N f true) M w)
  else MomentFive.run o N M w s

theorem base (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    n+1+Arena.entries N ≤ units o N M w := by
  have he := MomentIsland.entries N (colour N)
  unfold units splitCost MomentFive.units
  split <;> omega

theorem split_le (o : Order (Fin n)) {N : Input n} (M : ℕ) (w : Rows n p)
    (hc : Closed N (colour N)) : units o N M w ≤ splitCost o N M w (colour N) := by
  rw [units]
  split
  · exact le_rfl
  next h =>
    unfold splitCost
    rcases unsplit hc h with e | e
    · rw [e]; exact Nat.le_add_right _ _
    · rw [e]; exact Nat.le_add_left _ _

end DyadicRank.MomentPeel
