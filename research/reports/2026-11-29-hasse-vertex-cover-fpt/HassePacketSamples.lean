import HassePacketTables

/-! Five sample words and the first miss of a receipt. The offsets
are relative to its own start. The inspection theorem applies to
every offset, including those omitted by this executable check. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def offsets (n : ℕ) := [0,n/3,n/2,2*n/3,n-1,n]

def sample (keys : List ℕ) (r : Receipt) :=
  (summary keys r,(offsets (r.1.2-r.1.1)).map (WidthPackets.readWord r.2))

theorem sample_eq (keys : List ℕ) (r : Receipt) :
    (sample keys r).2 = (offsets (r.1.2-r.1.1)).map fun j => (decode r).2[j]? := by
  dsimp only [sample,decode]
  exact List.map_congr_left fun j _ => WidthPackets.readWord_eq r.2 j

theorem collected {I : Input} {xs : Issued.Ranges} {stop : ℕ}
    (keys : List ℕ) (skip depth : ℕ) (fits : stop ≤ pairedTicks I)
    (order : Issued.Spaced 0 stop xs) :
    ∃ u rs, collect I (sample keys) skip depth stop xs = some (u,rs) ∧
      Aligned I u ∧ u.acc.steps = stop ∧
      rs.map Prod.snd = xs.map fun r =>
        (offsets (r.2-r.1)).map fun j => (reference I r).2[j]? := by
  obtain ⟨u,rows,valid,time,out,eq⟩ := collect_spec I (sample keys) skip depth stop xs fits order
  refine ⟨u,_,out,valid,time,?_⟩
  let pick := fun r : (ℕ × ℕ) × List ℕ => (offsets (r.1.2-r.1.1)).map fun j => r.2[j]?
  have mapped := congrArg (List.map pick) eq
  rw [List.map_map,List.map_map] at mapped
  rw [List.map_map]
  refine Eq.trans ?_ mapped
  exact List.map_congr_left fun r _ => sample_eq keys r

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
