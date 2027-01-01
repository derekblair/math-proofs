import HasseGapRuns
import HasseUnitPacketRun

/-! Compare arbitrary cuts in the unit division with two surveys
started at the header. The cuts need not be row boundaries. In
particular, an interval may span many rows of the repeated packet. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {s u : Active} {w a b stop : ℕ} {xs : Issued.Ranges}

def block (w start a b : ℕ) :=
  ((DivisionGaps.localWords (w+1)).drop (a-start)).take (b-a)

theorem slice_eq (h : 3 ≤ w) (entry : Aligned I s) (pass : check w s = some u)
    (left : s.acc.steps ≤ a) (le : a ≤ b) (right : b ≤ u.acc.steps) :
    ((allCodes I).drop a).take (b-a) = block w s.acc.steps a b := by
  have time := (live h entry pass).1
  unfold check at pass
  obtain ⟨_,_,_,_,codes⟩ := packet_slice entry pass
  have fits : b-s.acc.steps ≤ ((packets w).flatMap Packet.words).length := by
    rw [duration w h]
    omega
  have pre : ((allCodes I).drop s.acc.steps).take (b-s.acc.steps) =
      (DivisionGaps.localWords (w+1)).take (b-s.acc.steps) := by
    rw [codes,List.take_append_of_le_length fits,exact_words w h]
  have shift : (allCodes I).drop a = ((allCodes I).drop s.acc.steps).drop (a-s.acc.steps) := by
    rw [List.drop_drop,Nat.add_sub_of_le left]
  rw [shift,block,List.take_drop,List.take_drop (i := b-a),
    show a-s.acc.steps+(b-a) = b-s.acc.steps by omega,pre]

/-- Both tables must contain exactly the summaries of this same
ordered block. Membership of the interval in the schedule matters. -/
theorem slice_tables (h : 3 ≤ w) (entry : Aligned I s) (pass : check w s = some u)
    (left : s.acc.steps ≤ a) (right : b ≤ u.acc.steps) (keys : List ℕ) (d e : ℕ)
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs) (hole : (a,b) ∈ xs) :
    let words := block w s.acc.steps a b
    ((a,b),words.foldl WordRuns.one WordRuns.start) ∈ (GapRuns.survey I d stop xs).2 ∧
    ((a,b),GapFrequency.bins keys (fun z => (words.filter (· == z)).length)) ∈
      (GapFrequency.survey I keys e stop xs).2 := by
  obtain ⟨_,pos,last⟩ := order.bounds hole
  change a < b at pos
  change b ≤ stop at last
  have size : a+(((allCodes I).drop a).take (b-a)).length = b := by
    rw [List.length_take,List.length_drop,(capture_all I).2,min_eq_left (by omega),
      Nat.add_sub_of_le pos.le]
  dsimp only
  rw [← slice_eq h entry pass left pos.le right,
    (GapRuns.survey_spec I d 0 stop xs fits order).2,
    (Reissue.replay_spec I 0 stop xs fits order).2,GapRuns.tabulate,Reissue.slices,List.map_map,
    GapFrequency.survey_map keys e fits order]
  refine ⟨List.mem_map.mpr ⟨(a,b),hole,?_⟩,List.mem_map.mpr ⟨(a,b),hole,rfl⟩⟩
  simp only [Function.comp_apply,size]

end HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
