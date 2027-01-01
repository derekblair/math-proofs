import HasseTileQueries
import HassePairedEvents

/-! Compare a point query in a proposed group with an actual
single instruction issued after a shorter seek from the very same
checkpoint. Neither search has to use the other's grouping. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {I : Input} {keep : ℕ → Bool}

def preview (p : Recorder I keep) (depth : ℕ) : Tile :=
  match p.state.pc with
  | none => ⟨[],0⟩
  | some l => (advance pairedCode pairedMatch depth l p.state.stacks).2.2

theorem preview_eq (p : Recorder I keep) (depth j : ℕ) (hit : j < (p.preview depth).ticks) :
    (p.preview depth).wordAt j = ((allCodes I).drop p.state.acc.steps)[j]? := by
  rw [Tile.wordAt_eq]
  have lt : j < (p.preview depth).expand.length := by rw [Tile.length]; exact hit
  cases pc : p.state.pc with
  | none => rw [preview,pc] at hit; exact (Nat.not_lt_zero j hit).elim
  | some l =>
    have rest := p.valid.path.remaining
    rw [pc] at rest
    have path := (advance_ok pairedCode pairedMatch depth l p.state.stacks).1
    obtain ⟨tail,split,_⟩ := path.cut rest
    rw [preview,pc] at lt ⊢
    rw [allCodes,codes,← List.map_drop,split,List.getElem?_append_left lt]

theorem preview_literal (p : Recorder I keep) (depth other j : ℕ)
    (hit : j < (p.preview depth).ticks) :
    ((Queries.mk [j] []).visit (p.preview depth)).rev.head? =
      (((p.seek other j).observe 1).2).head? := by
  rw [Queries.visit_eq,Queries.single_eq,← Tile.wordAt_eq,p.preview_eq depth j hit,
    ((p.seek other j).observe_spec 1).2,seek_time]
  have head (xs : List ℕ) : (xs.take 1).head? = xs.head? := by cases xs <;> rfl
  rw [head,List.head?_drop,List.getElem?_drop]
  rcases le_total (p.state.acc.steps+j) (pairedTicks I) with fits | pastHalt
  · rw [min_eq_left fits]
  · rw [min_eq_right pastHalt,List.getElem?_eq_none ((capture_all I).2.le.trans pastHalt),
      List.getElem?_eq_none (capture_all I).2.le]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
