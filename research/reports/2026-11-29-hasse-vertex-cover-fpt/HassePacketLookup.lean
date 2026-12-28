import HassePacketViews
import HassePacketExact
import HassePairedFront

/-! A strict submission may start and end inside the paired run.
Use its own grouping to recover each compiled instruction, including
instructions between the first and last rows of a cycle. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {s u : Active} {xs : List Packet}

theorem packet_slice (h : Aligned I s)
    (ok : xs.foldl (acceptPacket pairedCode pairedMatch) (some s) = some u) :
    ∃ vs : List (TileView Bus (Label pairedBody.Lbl)),
      lookupPackets pairedCode pairedMatch s xs = findShot pairedCode vs ∧
      (vs.flatMap fun x => x.edges pairedCode).length = (xs.flatMap Packet.words).length ∧
      (pairedLog I).drop s.acc.steps =
        (vs.flatMap fun x => x.edges pairedCode) ++ (pairedLog I).drop u.acc.steps ∧
      (allCodes I).drop s.acc.steps = xs.flatMap Packet.words ++ (allCodes I).drop u.acc.steps := by
  obtain ⟨vs,saved,_,links⟩ := indexPackets_ok ok
  obtain ⟨valid,words⟩ := h.retry_sound (strict_retry ok)
  have split := (h.remaining.unique (links.append valid.remaining) rfl rfl).1
  have left := congrArg List.length split
  have right := congrArg List.length words
  rw [List.length_append] at left
  simp only [unread,List.length_map,List.length_append] at right
  simp only [unread,List.map_drop] at words
  refine ⟨vs,?_,Nat.add_right_cancel (left.symm.trans right),split,words⟩
  rw [lookupPackets,saved]

/-- An accepted empty window misses everywhere. In a nonempty
window the first miss is exactly the submitted length. -/
theorem packet_miss (h : Aligned I s)
    (ok : xs.foldl (acceptPacket pairedCode pairedMatch) (some s) = some u) (j : ℕ) :
    lookupPackets pairedCode pairedMatch s xs j = none ↔ (xs.flatMap Packet.words).length ≤ j := by
  obtain ⟨vs,reader,size,_⟩ := packet_slice h ok
  rw [reader,← size,← List.getElem?_eq_none_iff,← findShot_eq]
  cases findShot pairedCode vs j <;> simp

/-- The offset is local to the submission. The full step and its
minimal source prefixes are certified at the corresponding absolute
position. No second search from the header enters the lookup. -/
theorem packet_lookup (h : Aligned I s)
    (ok : xs.foldl (acceptPacket pairedCode pairedMatch) (some s) = some u)
    (j : ℕ) (lt : j < (xs.flatMap Packet.words).length) :
    ∃ x, lookupPackets pairedCode pairedMatch s xs j = some x ∧
      CompiledAt I (s.acc.steps+j) x ∧ (xs.flatMap Packet.words)[j]? = some x.code := by
  obtain ⟨vs,reader,size,split,words⟩ := packet_slice h ok
  have hit := lt_of_lt_of_eq lt size.symm
  have edge : (pairedLog I)[s.acc.steps+j]? = (findShot pairedCode vs j).map Shot.edge := by
    rw [← List.getElem?_drop,split,List.getElem?_append_left hit,findShot_eq]
  have word : (allCodes I)[s.acc.steps+j]? = (xs.flatMap Packet.words)[j]? := by
    rw [← List.getElem?_drop,words,List.getElem?_append_left lt]
  rw [reader]
  cases result : findShot pairedCode vs j with
  | none =>
    have miss := (packet_miss h ok j).mp (by rw [reader,result])
    exact (not_le.mpr lt miss).elim
  | some x =>
    obtain ⟨l,v,rfl⟩ := findShot_exposed pairedCode result
    rw [result,Option.map_some] at edge
    refine ⟨_,rfl,at_exposed I _ l v edge,?_⟩
    rw [← word,allCodes,codes,List.getElem?_map,edge,Option.map_some,(expose_step pairedCode l v).2.2]

end HasseCounting.Stack.SampleSweep.Segment.Witness
