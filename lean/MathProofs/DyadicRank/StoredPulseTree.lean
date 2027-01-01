import MathProofs.DyadicRank.StoredPulseStream

/-! Flatten only the collision control. Each leaf supplies its
local gates once, with register names relative to the leaf. The
script is a specification of the event order, not a stack. -/
noncomputable section
namespace DyadicRank.StoredPulse
open StoredJet (Program Site)
open StoredOffset (Tree Frame push)
open StoredSink (State)
open StoredSink.Links (plus_size minus_size)
open Tape.Formula (slot)
variable {n p k t : ℕ} {P : Program n p}

def script : {P : Program n p} → Tree P → List (Event n p)
  | P, .leaf _ => gates P.code
  | _, @Tree.plus _ _ P Q l r =>
    let i := slot (Site n p) (P.k+Q.k+1) 0
    let j := slot (Site n p) (P.k+Q.k+1) 1
    script l ++ [.up] ++ script r ++ [.down] ++ gates [(i,.add i j)]
  | _, @Tree.minus _ _ P l =>
    let i := slot (Site n p) (P.k+1) 0
    let j := slot (Site n p) (P.k+1) 1
    script l ++ gates [(j,.const (-1)),(i,.mul i j)]

set_option maxHeartbeats 800000 in
theorem scan_script (v : Tree P) (A : ℕ) (a : Frame k P.k) (y : State t) :
    scan k A (script v) (a.base,y) = (a.base,v.run A a y) := by
  induction v generalizing y with
  | leaf v =>
    rw [script,scan_gates,Tree.run,v.sound]
  | @plus P Q l r hl hr =>
    have h := plus_size P Q le_rfl
    have left := hl (push a (by decide : 0 ≤ 1) h.1).1 y
    rw [stay] at left
    simp only [script,scan_append,left,scan,step,rise_eq a h.2.1,
      hr (push a (by decide : 1 ≤ 1) h.2.1).1,fall_eq a h.2.1,Tree.run]
    erw [scan_gates A a]
    rfl
  | @minus P l hl =>
    have h := minus_size P le_rfl
    have left := hl (push a (by decide : 0 ≤ 1) h.1).1 y
    rw [stay] at left
    rw [script,scan_append,left]
    erw [scan_gates A a]
    rfl

end DyadicRank.StoredPulse
