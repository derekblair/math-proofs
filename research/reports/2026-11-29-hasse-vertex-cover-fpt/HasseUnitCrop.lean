import HasseTileSlice
import HasseUnitSlices

/-! An ordered receipt for a gap inside a unit pass. Reading the
receipt does not expand the repeated rows or the long zero bands. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def receipt (w start a b : ℕ) :=
  TileSlice.crop ((packets w).map Prod.snd) (a-start) (b-start)

theorem receipt_eq {w start a b : ℕ} (h : 3 ≤ w) (left : start ≤ a) :
    (receipt w start a b).flatMap Tile.expand = block w start a b := by
  have eq : ((packets w).map Prod.snd).flatMap Tile.expand = (packets w).flatMap Packet.words := by
    rewrite [List.flatMap_map]; rfl
  rw [receipt,TileSlice.crop_eq,eq,exact_words w h,
    show b-start-(a-start) = b-a by omega,block]

variable {I : Input} {s u : Active} {w a b : ℕ}

theorem ordered (h : 3 ≤ w) (entry : Aligned I s) (pass : check w s = some u)
    (left : s.acc.steps ≤ a) (le : a ≤ b) (right : b ≤ u.acc.steps) :
    (receipt w s.acc.steps a b).flatMap Tile.expand = ((allCodes I).drop a).take (b-a) := by
  rw [receipt_eq h left,slice_eq h entry pass left le right]

/-- The compressed fold supplies the two survey rows without
constructing the list referred to in the statement of ordered. -/
theorem receipt_tables {stop : ℕ} {xs : Issued.Ranges}
    (h : 3 ≤ w) (entry : Aligned I s) (pass : check w s = some u)
    (left : s.acc.steps ≤ a) (right : b ≤ u.acc.steps) (keys : List ℕ) (d e : ℕ)
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs) (hole : (a,b) ∈ xs) :
    let tally := (receipt w s.acc.steps a b).foldl Tally.visit Tally.start
    ((a,b),tally.runs) ∈ (GapRuns.survey I d stop xs).2 ∧
    ((a,b),GapFrequency.bins keys tally.hits) ∈ (GapFrequency.survey I keys e stop xs).2 := by
  let ts := receipt w s.acc.steps a b
  have hits : (ts.foldl Tally.visit Tally.start).hits =
      fun z => ((ts.flatMap Tile.expand).filter (· == z)).length := by
    funext z
    rw [(Tally.fold_spec Tally.start ts z).2,
      show Tally.start.hits z = 0 by simp [Tally.start,Tally.hits],Nat.zero_add]
  dsimp only
  unfold ts at hits
  rw [hits,Tally.runs_fold,receipt_eq h left]
  exact slice_tables h entry pass left right keys d e fits order hole

end HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
