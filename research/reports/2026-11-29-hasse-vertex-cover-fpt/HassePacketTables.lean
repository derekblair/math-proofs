import HassePacketRemainder
import HasseGapRuns

/-! Project each accepted receipt to two summaries before advancing.
The right clock is recomputed from the tiles. Both projections must
agree with the separate grouped surveys, at unrelated search depths. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def summary (keys : List ℕ) (r : Receipt) :=
  let t := (r.2.map Prod.snd).foldl Tally.visit Tally.start
  let bounds := (r.1.1,r.1.1+t.steps)
  ((bounds,t.runs),(bounds,GapFrequency.bins keys t.hits))

private theorem summary_eq (keys : List ℕ) (r : Receipt) :
    let ws := r.2.flatMap Packet.words
    let bounds := (r.1.1,r.1.1+ws.length)
    summary keys r = ((bounds,ws.foldl WordRuns.one WordRuns.start),
      (bounds,GapFrequency.bins keys fun z => (ws.filter (· == z)).length)) := by
  let ts := r.2.map Prod.snd
  have expand : ts.flatMap Tile.expand = r.2.flatMap Packet.words := by
    unfold ts
    rewrite [List.flatMap_map]; rfl
  have size : (ts.foldl Tally.visit Tally.start).steps = (r.2.flatMap Packet.words).length := by
    rw [(Tally.fold_spec Tally.start ts 0).1,expand,show Tally.start.steps = 0 from rfl,Nat.zero_add]
  have hits : (ts.foldl Tally.visit Tally.start).hits =
      fun z => ((r.2.flatMap Packet.words).filter (· == z)).length := by
    funext z
    rw [(Tally.fold_spec Tally.start ts z).2,expand,
      show Tally.start.hits z = 0 by simp [Tally.start,Tally.hits],Nat.zero_add]
  unfold ts at size hits expand
  dsimp only [summary]
  rewrite [size,hits,Tally.runs_fold,expand]; rfl

theorem tables (I : Input) (keys : List ℕ) (skip depth a b stop : ℕ) (xs : Issued.Ranges)
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs) :
    ∃ u rs, collect I (summary keys) skip depth stop xs = some (u,rs) ∧
      Aligned I u ∧ u.acc.steps = stop ∧
      rs.map Prod.fst = (GapRuns.survey I a stop xs).2 ∧
      rs.map Prod.snd = (GapFrequency.survey I keys b stop xs).2 := by
  obtain ⟨u,rows,valid,time,out,eq⟩ := collect_spec I (summary keys) skip depth stop xs fits order
  have blocks := (ordered eq 0 fits order).2
  refine ⟨u,_,out,valid,time,?_⟩
  rw [(GapRuns.survey_spec I a 0 stop xs fits order).2,
    (GapFrequency.survey_spec I keys b 0 stop xs fits order).2,← blocks,
    GapRuns.tabulate,GapFrequency.tabulate]
  simp only [List.map_map]
  constructor
  · exact List.map_congr_left fun r _ => congrArg Prod.fst (summary_eq keys r)
  · exact List.map_congr_left fun r _ => congrArg Prod.snd (summary_eq keys r)

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
