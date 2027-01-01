import MathProofs.DyadicRank.MomentSepBid
import MathProofs.DyadicRank.MomentPackedAddrOnce
import MathProofs.DyadicRank.MomentJointFindThreshold

/-! The ranking hypotheses never enter the code. Collect every
universal outgoing row and compute the partition on the erased input.
The seven calls read restrictions of the original lists. -/
noncomputable section
namespace DyadicRank.MomentSep
open Batch (bits)
open MomentJoint (Universal Above)
open MomentPacked.Cursor (once once_spec surcharge)
open MomentTrial (Runs base survey)
open MomentWire (answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Flag n} {w : Rows n p}

def hubs (N : Input n) := Finset.univ.filter fun x => MomentDensity.degree N x = n-1

theorem mem_hubs (hn : ∀ x, x ∉ N x) (x : Fin n) :
    x ∈ hubs N ↔ Universal N x := by
  simp only [hubs,Finset.mem_filter,Finset.mem_univ,true_and,MomentJoint.full_iff hn]

def colour (N : Input n) (S : Finset (Fin n)) := MomentDensity.side (erase N S) 2

theorem closed (N : Input n) (S : Finset (Fin n)) : Closed N S (colour N S) :=
  (closed_iff _ _ _).mpr (MomentDensity.closed _ _)

theorem recovered (hl : MomentDensity.Eligible (erase N S) 2 f) (hr : Above (erase N S) 2 f) :
    colour N S = f := by
  funext x
  exact Bool.eq_iff_iff.mpr ⟨MomentDensity.contains hl x,
    fun h => (MomentDensity.side_iff _ _ _).mpr (hr x h)⟩

def winner (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (M : ℕ) (w : Rows n p) :=
  best o N S (colour N S) M w

theorem winner_good (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (S : Finset (Fin n))
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Good N w (winner o N S M w) :=
  pick_good (call_good o hn hm hw hp) (seven_good o hn (closed N S) hm hw hp)

def select (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (M : ℕ) (w : Rows n p) :=
  MomentTrial.bind (once (erase N S) p) (measure o N S M w)

def traffic (N : Input n) (S : Finset (Fin n)) (M p : ℕ) :=
  (MomentPacked.fee (erase N S) p + 6*n + base (erase N S)*surcharge (bits n) p) +
    (8*survey N M p + (8*Arena.entries N+23)*width (bits n) (bits (Arena.entries N)))

theorem select_spec (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n))
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) :
    Runs (answerBits n M p) (select o N S M w) (winner o N S M w) (traffic N S M p) :=
  Runs.next (b := measure o N S M w) (once_spec (erase N S) hm hp)
    (measure_spec o N S (colour N S) hm hw (by omega))

end DyadicRank.MomentSep
