import MathProofs.DyadicRank.MomentDuoPair
import MathProofs.DyadicRank.MomentIslandRoot

/-! Read the supplied order and test the raw lists. On a blank
root split, let each padded side make its own choice. A crossing
in either direction sends the full input to the original writer. -/
noncomputable section
namespace DyadicRank.MomentDuo
open Batch (bits)
open MomentChoice (Reply)
open MomentIsland (test side part)
open MomentWire (Cells answerBits)
open Route (Input)
open Sieve.Pinned
variable {n p : ℕ}

def half (o : Order (Fin n)) (N : Input n) (b : Bool) := part N (side o) b

def units (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  if test N (side o) then
    MomentFive.units o (half o N false) M w + MomentFive.units o (half o N true) M w
  else MomentFive.units o N M w

def request (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  if test N (side o) then
    capacity (MomentFive.request o (half o N false) M w) (MomentFive.request o (half o N true) M w)
      (answerBits n M p)
  else MomentFive.request o N M w

def boundary (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  if test N (side o) then
    MomentSplice.edge (MomentFive.boundary o (half o N false) M w)
      (MomentFive.boundary o (half o N true) M w) (answerBits n M p)
  else MomentFive.boundary o N M w

def route (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (f : Fin n → Bool)
    (s : Cells) : Reply n M p :=
  if test N f then
    pair f (MomentFive.run o (part N f false) M w s) (MomentFive.run o (part N f true) M w)
  else MomentFive.run o N M w s

/-- Logical allowance for row heads, arc tests and switch lookups.
Reserve the full scan even when a crossing ends the test early. -/
def lookupRate (h p : ℕ) := (6+(2+p))*(Cache.Slots.transfer h h+h+2)

def fee (n e p a : ℕ) := a+(n+1+e)*lookupRate (bits n) p

def front (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  fee n (Arena.entries N) p (Route.mask (right o.vertices)).cost

def run (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    Reply n M p :=
  let a := Route.mask (right o.vertices)
  let x := route o N M w (Route.member a) s
  (x.1,x.2+fee n (Arena.entries N) p a.cost)

theorem base (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    n+1+Arena.entries N ≤ units o N M w := by
  have he := MomentIsland.entries N (side o)
  unfold units half MomentFive.units
  split <;> omega

end DyadicRank.MomentDuo
