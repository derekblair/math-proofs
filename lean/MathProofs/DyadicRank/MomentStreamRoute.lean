import MathProofs.DyadicRank.MomentStreamImage
import MathProofs.DyadicRank.MomentSepFeed

/-! Consume the two header fields directly. The seven-call branch
uses the set denoted by the bitmap. Its downstream solver still
uses the original logical graph and logical membership interface. -/
noncomputable section
namespace DyadicRank.MomentStream
open Batch (bits)
open MomentSep (plan dispatch)
open MomentTrial (base)
open MomentWire (Cells)
open Route (Input)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p : ℕ} {N : Input n} {a b : Bank}

def choose (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (d : Index n) (s : Cells) :=
  if d.several then MomentSep.execute o N (members d) M w s
  else match d.first with
    | none => MomentPacked.Cursor.execute o N M w s
    | some x => MomentJoint.run o N x M w s

theorem choose_eq (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (s : Cells) {d : Index n}
    (h : Valid d (found N)) : choose o N M w d s = (plan o N M w).run s := by
  rw [choose,h.1,h.2.1,members_eq h]
  exact MomentSep.Marks.route_eq o N M w s

def run (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells)
    (e : ℕ) (b a : Bank) :=
  let u := scan n e b a
  let t := choose o N M w u.table s
  (t.1,t.2+(n+1+e)*MomentJoint.searchRate (bits n) (bits M) p+u.cost)

theorem run_eq (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (s : Cells)
    (hr : Encoded N b) (hb : n*bits n ≤ a.size) :
    let t := dispatch o N M w s
    run o N M w s (Arena.entries N) b a =
      (t.1,t.2+cost n (Arena.entries N) (found N).length) := by
  obtain ⟨_,hv,hc⟩ := scan_spec hr hb
  rw [run,dispatch]
  dsimp only [base]
  rw [choose_eq o M w s hv,hc]

end DyadicRank.MomentStream
