import MathProofs.DyadicRank.StoredChoiceStream

/-! A complete accepting trace returns the entering offset and
produces the same writer state as direct program relocation. -/
noncomputable section
namespace DyadicRank.StoredChoice
open StoredJet (Program)
open StoredPulse (Event scan scan_append scan_gates step stay rise_eq fall_eq)
open StoredOffset (Frame route push child split root root_eq)
open StoredBuild.Block (move)
open StoredSink (State drain drain_append Driver finish)
open StoredSink.Links (plus_size minus_size)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Batch (bits)
variable {n p k t : ℕ} {es : List (Event n p)} {P : Program n p}

set_option maxHeartbeats 1000000 in
theorem Emits.scan_eq (h : Emits es P) (A : ℕ) (a : Frame k P.k) (y : State t) :
    scan k A es (a.base,y) = (a.base,drain A (move (route a) P.code) y) := by
  induction h generalizing y with
  | leaf P => exact scan_gates A a P.code y
  | @plus es fs P Q _ _ hl hr =>
    have hu := plus_size P Q le_rfl
    have left := hl (push a (by decide : 0 ≤ 1) hu.1).1 y
    rw [stay] at left
    simp only [scan_append,left,scan,step,rise_eq a hu.2.1,
      hr (push a (by decide : 1 ≤ 1) hu.2.1).1,fall_eq a hu.2.1]
    rw [addTail_eq n p (P.k+Q.k)]
    dsimp only [addTail]
    erw [scan_gates A a]
    simp only [StoredPad.plus,split,drain_append]
    erw [child a (by decide : 0 ≤ 1) hu.1 P.code,child a (by decide : 1 ≤ 1) hu.2.1 Q.code]
    rfl
  | @minus es P _ hl =>
    have hu := minus_size P le_rfl
    have left := hl (push a (by decide : 0 ≤ 1) hu.1).1 y
    rw [stay] at left
    rw [scan_append,left,negTail_eq n p P.k]
    dsimp only [negTail]
    erw [scan_gates A a]
    simp only [StoredPad.minus,split,drain_append]
    erw [child a (by decide : 0 ≤ 1) hu.1 P.code]
    rfl

def write (k L : ℕ) (es : List (Event n p)) (d : Bank) : State (L+1) :=
  let A := bits (StoredSource.capacity n p L)
  let y : State (L+1) := ⟨d,Arena.narrow (bits (L+1)) 0,0⟩
  let z := scan k A es ((root k).base,y)
  finish A (StoredNumber.width n p k) z.2

theorem Emits.write_eq (h : Emits es P) (L : ℕ) (d : Bank) :
    write P.k L es d = StoredSink.prepare L P d := by
  dsimp only [write]
  rw [h.scan_eq,root_eq,Driver.move_id]
  rfl

theorem Emits.same (h : Emits es P) (v : StoredOffset.Tree P) (L : ℕ) (d : Bank) :
    write P.k L es d = StoredPulse.write v L d := by
  rw [h.write_eq,StoredPulse.write_eq,StoredOffset.Tree.close_eq]

end DyadicRank.StoredChoice
