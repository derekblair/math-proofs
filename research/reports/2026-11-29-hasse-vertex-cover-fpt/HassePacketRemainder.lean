import HasseGapPackets
import HasseGapRemainder
import HasseWidthAcceptance
import HassePairedFront

/-! A list of packet receipts serves the entire complement. Removing
completed first probes from that list preserves the other blocks in
order, even when a fresh observation uses a different search depth. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
open HasseVertexCoverFPT Replay.Batch Replay.Batch.Issued DivisionGaps
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {stop prior n : ℕ} {xs : Ranges} {rows : List Receipt}

def block (r : Receipt) := (r.1.1,r.2.flatMap Packet.words)

theorem ordered (eq : rows.map decode = xs.map (reference I)) (depth : ℕ)
    (fits : stop ≤ pairedTicks I) (order : Spaced 0 stop xs) :
    rows.map Prod.fst = xs ∧ rows.map block = (Reissue.replay I depth stop xs).2 := by
  rw [(Reissue.replay_spec I depth stop xs fits order).2]
  have spans := congrArg (List.map Prod.fst) eq
  have words := congrArg (List.map fun r : (ℕ × ℕ) × List ℕ => (r.1.1,r.2)) eq
  rw [List.map_map,List.map_map] at spans words
  exact ⟨spans.trans (List.map_id xs),words⟩

def retain (n : ℕ) (rows : List Receipt) := rows.filter fun r => !DivisionGaps.chosen n r.1

theorem retain_eq (eq : rows.map decode = (gaps stop xs).map (reference I))
    (le : n ≤ 49) (old : Issued.count stop xs = some prior)
    (valid : ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop)
    (holes : ∀ k < n, (left k,right k) ∈ gaps stop xs) :
    (retain n rows).map decode = (gaps stop (xs ++ windows n)).map (reference I) := by
  have filtered := congrArg (List.filter fun r : (ℕ × ℕ) × List ℕ => !DivisionGaps.chosen n r.1) eq
  rw [List.filter_map,List.filter_map] at filtered
  rw [DivisionGaps.remaining le old valid holes]
  exact filtered

/-- A relative lookup is a compiled action. At or beyond the
exclusive right endpoint the saved receipt returns no word. -/
theorem inspect (eq : rows.map decode = xs.map (reference I))
    (fits : stop ≤ pairedTicks I) (order : Spaced 0 stop xs)
    {r : Receipt} (mem : r ∈ rows) (depth j : ℕ) :
    (WidthPackets.readWord r.2 j = none ↔ r.1.2-r.1.1 ≤ j) ∧
    (j < r.1.2-r.1.1 → ∃ x, inspectAt I depth (r.1.1+j) = some x ∧
      CompiledAt I (r.1.1+j) x ∧ WidthPackets.readWord r.2 j = some x.code) := by
  have hit : decode r ∈ xs.map (reference I) := by
    rw [← eq]
    exact List.mem_map.mpr ⟨r,mem,rfl⟩
  obtain ⟨s,hs,same⟩ := List.mem_map.mp hit
  change (s,((allCodes I).drop s.1).take (s.2-s.1)) = (r.1,r.2.flatMap Packet.words) at same
  obtain ⟨rfl,words⟩ := Prod.mk.inj same
  have bound := (order.bounds hs).2.2.trans fits
  rw [WidthPackets.readWord_eq,← words]
  constructor
  · rw [List.getElem?_eq_none_iff,List.length_take,List.length_drop,(capture_all I).2,
      min_eq_left (by omega)]
  · intro lt
    obtain ⟨x,found,step,code⟩ := inspect_compiled I depth (r.1.1+j) (by omega)
    exact ⟨x,found,step,by rw [List.getElem?_take_of_lt lt,List.getElem?_drop,code]⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
