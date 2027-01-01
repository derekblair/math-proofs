import HassePairedGuided

/-! The original recorder and the new two-execution program use
identical tile boundaries. Even their choices of affine spans agree,
before expansion to action words or comparison of final clocks. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private def collectTiles (depth fuel : ℕ) (s : Active) (acc : List Tile) :=
  walk pairedCode pairedMatch depth (fun xs t => t :: xs) (fun _ _ => false)
    fuel ⟨s.pc,s.stacks,acc⟩

private theorem collect_packets {I : Input} (depth fuel : ℕ)
    (s : Active) (h : Aligned I s) (acc : List Tile)
    (halt : (collectTiles depth fuel s acc).pc = none) :
    ∃ xs : List Packet,
      (collectTiles depth fuel s acc).acc.reverse = acc.reverse ++ xs.map Prod.snd ∧
      xs.foldl (acceptPacket pairedCode pairedMatch) (some s) =
        some (sendPackets I depth s h (some s)).1 := by
  induction fuel generalizing s acc with
  | zero =>
    obtain ⟨j,w,b⟩ := s
    change j = none at halt
    subst j
    rw [sendPackets]
    exact ⟨[],(List.append_nil _).symm,rfl⟩
  | succ n ih =>
    obtain ⟨j,w,b⟩ := s
    cases j with
    | none =>
      rw [sendPackets]
      exact ⟨[],(List.append_nil _).symm,rfl⟩
    | some l =>
      let y := offer pairedCode pairedMatch depth l w
      let x : Packet := (y.1,y.2.2.2)
      let next := Replay.Batch.deposit b y.2
      have step : acceptPacket pairedCode pairedMatch (some ⟨some l,w,b⟩) x = some next :=
        offer_accept pairedCode pairedMatch depth l w b
      have path := (advance_ok pairedCode pairedMatch depth l w).1
      rw [← offer_eq] at path
      have valid : Aligned I next := h.deposit (r := y.2) path
      have unfoldStep : collectTiles depth (n+1) ⟨some l,w,b⟩ acc =
          collectTiles depth n next (x.2 :: acc) := by
        change collectTiles depth n (Replay.Batch.deposit b (advance pairedCode pairedMatch depth l w))
          ((advance pairedCode pairedMatch depth l w).2.2 :: acc) = _
        rw [← offer_eq]
      rw [unfoldStep] at halt ⊢
      obtain ⟨xs,tiles,pass⟩ := ih (s := next) (acc := x.2 :: acc) valid halt
      refine ⟨x :: xs,?_,?_⟩
      · rw [tiles,List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons]
      · rw [List.foldl_cons,step,pass]
        conv_rhs => rw [sendPackets]
        change _ = some (sendPackets I depth next valid
          (acceptPacket pairedCode pairedMatch (some ⟨some l,w,b⟩) x)).1
        rw [step]

theorem recorded_packets (I : Input) (depth : ℕ) :
    ∃ xs : List Packet, (recordAll I depth).acc.reverse = xs.map Prod.snd ∧
      CompletePackets I xs (guidedPair I depth).1 := by
  have halt := sufficient I depth (pairedTicks I) (fun xs t => t :: xs) ([] : List Tile) le_rfl
  obtain ⟨xs,tiles,pass⟩ := collect_packets depth (pairedTicks I) (origin I)
    (aligned_start I) [] halt
  refine ⟨xs,?_,pass,(guided_pair I depth).1⟩
  unfold recordAll
  rw [run_eq]
  exact tiles

/-- Existential completeness is over packet encodings. A malformed
encoding may fail even when its clipped expansion happens to be right. -/
theorem packets_iff (I : Input) (zs : List ℕ) :
    (∃ xs u, CompletePackets I xs u ∧ xs.flatMap Packet.words = zs) ↔
      zs = (walkPaired I capture []).1.2.reverse := by
  constructor
  · rintro ⟨xs,u,ok,rfl⟩
    exact (packets_complete ok).2.1.trans (capture_all I).1.symm
  · intro e
    obtain ⟨xs,_,ok⟩ := recorded_packets I 0
    exact ⟨xs,_,ok,((packets_complete ok).2.1.trans (capture_all I).1.symm).trans e.symm⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
