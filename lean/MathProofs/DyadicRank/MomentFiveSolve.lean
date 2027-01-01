import MathProofs.DyadicRank.MomentFivePlan

/-! Dispatch on the root value returned by the tape. The local branch
has one logical enumeration and grouping allowance per issued record.
Charge the old selector setup on every path. -/
noncomputable section
namespace DyadicRank.MomentFive
open Batch (bits)
open MomentFusion (fee plan score)
open MomentLocal (reduced)
open MomentWire (Cells port)
open MomentChoice (Reply)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def recordRate (h : ℕ) := 6*Cache.Slots.transfer h h + 2*(3*h+1) + 3*h+1

def route (o : Order (Fin n)) (N G : Input n) (M : ℕ) (w : Rows n p)
    (v : ℕ) (s : Cells) : Reply n M p :=
  if prefer N G v then
    let y := MomentDomain.deliver (plan N) N M w s
    (y.1,fee o N M w + (y.2+(MomentTicket.meter (plan N) N).val*recordRate (bits n)))
  else
    let y := MomentRediscover.route o N G M w v s
    (y.1,fee o N M w+y.2)

def solve (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :=
  let G := reduced N M w
  route o N G M w (score o G p) s

theorem local_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s : Cells) (h : choose o N M w = true) :
    let y := MomentDomain.deliver (plan N) N M w s
    solve o N M w s = (y.1,fee o N M w + (y.2 + records N*recordRate (bits n))) := by
  unfold choose at h
  simp only [solve,route,ite_eq_left h,MomentTicket.meter_eq,records]

theorem old_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s : Cells) (h : ¬ choose o N M w = true) :
    solve o N M w s = MomentRediscover.solve o N M w s := by
  unfold choose at h
  simp only [solve,route,ite_eq_right h,MomentRediscover.solve]

theorem solve_iff (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (s : Cells) :
    (solve o N M w s).1 ≠ none ↔ request o N M w ≤ s.length := by
  rw [request]
  split
  next h =>
    rw [local_eq o N M w s h]
    exact MomentDomain.deliver_iff _ _ _ _ _
  next h =>
    rw [old_eq o N M w s h]
    exact MomentRediscover.solve_iff o N w hw s

end DyadicRank.MomentFive
