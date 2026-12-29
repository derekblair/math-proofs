import HasseMiddleGaps
import HasseUnitCrop

/-! Recover a whole ordered fragment from the cycle that was found
at a live dispatch. On the overlap with a unit pass the two receipts
must expand to the same list, even with different packet boundaries. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.MiddleCycle
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def receipt (s : Active) (t : Tile) (a b : ℕ) :=
  TileSlice.crop [t] (a-s.acc.steps) (b-s.acc.steps)

variable {I : Input} {s : Active} {fuel m a b : ℕ} {v : File Bus} {t : Tile}

theorem ordered (entry : Aligned I s) (ok : discover s fuel m = some (v,t))
    (left : s.acc.steps ≤ a) (le : a ≤ b) (right : b ≤ s.acc.steps+t.ticks) :
    (receipt s t a b).flatMap Tile.expand = ((allCodes I).drop a).take (b-a) := by
  obtain ⟨_,_,_,_,codes⟩ := packet_slice entry (strict ok).2
  rw [submission,List.flatMap_singleton,Packet.words] at codes
  have fits : b-s.acc.steps ≤ t.expand.length := by rw [Tile.length]; omega
  have shift : (allCodes I).drop a = ((allCodes I).drop s.acc.steps).drop (a-s.acc.steps) := by
    rw [List.drop_drop,Nat.add_sub_of_le left]
  rw [receipt,TileSlice.crop_eq,List.flatMap_singleton,
    show b-s.acc.steps-(a-s.acc.steps) = b-a by omega,shift,List.take_drop,List.take_drop,
    show a-s.acc.steps+(b-a) = b-s.acc.steps by omega,codes,List.take_append_of_le_length fits]

/-- Compare on the intersection. Neither containing interval needs
to have its endpoints inside the other. -/
theorem overlap {p q : Active} {w : ℕ} (entry : Aligned I s)
    (ok : discover s fuel m = some (v,t)) (h : 3 ≤ w)
    (dispatch : Aligned I p) (pass : UnitPackets.check w p = some q)
    (left : p.acc.steps ≤ a) (right : b ≤ q.acc.steps)
    (meet : max a s.acc.steps ≤ min b (s.acc.steps+t.ticks)) :
    let lo := max a s.acc.steps
    let hi := min b (s.acc.steps+t.ticks)
    (receipt s t lo hi).flatMap Tile.expand =
      (UnitPackets.receipt w p.acc.steps lo hi).flatMap Tile.expand := by
  dsimp only
  rw [ordered entry ok (le_max_right _ _) meet (min_le_right _ _),
    UnitPackets.ordered h dispatch pass (left.trans (le_max_left _ _)) meet
      ((min_le_left _ _).trans right)]

/-- Read a compiled instruction at a relative position in the
compressed fragment. Lookup need not reuse the cycle search depth. -/
theorem inspect {i : ℕ} (entry : Aligned I s) (ok : discover s fuel m = some (v,t))
    (left : s.acc.steps ≤ a) (right : b ≤ s.acc.steps+t.ticks) (depth : ℕ) (lt : i < b-a) :
    ∃ x, inspectAt I depth (a+i) = some x ∧ CompiledAt I (a+i) x ∧
      ((receipt s t a b).flatMap Tile.expand)[i]? = some x.code := by
  have fits := (live entry ok).1.le.trans_eq (paired_log I).2
  rw [clock] at fits
  obtain ⟨x,found,step,code⟩ := inspect_compiled I depth (a+i) (by omega)
  refine ⟨x,found,step,?_⟩
  rw [ordered entry ok left (by omega) right,List.getElem?_take_of_lt lt,List.getElem?_drop,code]

end HasseCounting.Stack.SampleSweep.Segment.Witness.MiddleCycle
