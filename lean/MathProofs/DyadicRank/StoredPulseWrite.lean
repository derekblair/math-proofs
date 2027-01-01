import MathProofs.DyadicRank.StoredPulseTree
import MathProofs.DyadicRank.StoredOffsetTraffic

/-! Return the same bank, cursor and writer charge with a single
offset and no stack arguments. The stream has no stop of its own.
The sink writes its stop once after consuming the last event. -/
noncomputable section
namespace DyadicRank.StoredPulse
open Arena (narrow)
open Batch (bits)
open StoredJet (Program)
open StoredOffset (Tree Built Stack root)
open StoredSink (State finish)
open StoredSink.Links (layers)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p : ℕ} {P : Program n p}

def write (v : Tree P) (L : ℕ) (d : Bank) : State (L+1) :=
  let A := bits (StoredSource.capacity n p L)
  let y : State (L+1) := ⟨d,narrow (bits (L+1)) 0,0⟩
  let z := scan P.k A (script v) ((root P.k).base,y)
  finish A (StoredNumber.width n p P.k) z.2

theorem write_eq (v : Tree P) (L : ℕ) (d : Bank) :
    write v L d = v.close L d := by
  dsimp only [write]
  rw [scan_script]
  rfl

theorem same (v : Built P (layers p)) (L : ℕ) (d : Bank) (s : Stack P.k (layers p)) :
    write v.val L d = (StoredOffset.write v L d s).1 :=
  (write_eq _ _ _).trans (StoredOffset.write_eq _ _ _ _).symm

end DyadicRank.StoredPulse
