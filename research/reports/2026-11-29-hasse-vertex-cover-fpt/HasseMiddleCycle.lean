import HassePacketLookup
import HasseTileIndex

/-! Fit one affine family at a live factor dispatch. The length is
specified in rows, independently of the fuel for finding a return.
A successful fit always passes the strict packet reader at that length. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.MiddleCycle
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def margin : ℕ := 16384

/-- Include row zero through row m. No shorter retry is allowed. -/
def discover (s : Active) (fuel m : ℕ) : Option (File Bus × Tile) :=
  match s.pc with
  | none => none
  | some l =>
    match Replay.Batch.loop pairedCode pairedMatch 0 l fuel l s.stacks with
    | none => none
    | some (w,_) =>
      Replay.Batch.check pairedCode pairedMatch fuel m l s.stacks (Replay.Batch.predict s.stacks w)

def submission (fuel : ℕ) (t : Tile) : List Packet := [(.cycle fuel,t)]

def finish (s : Active) (v : File Bus) (t : Tile) : Active :=
  Replay.Batch.deposit s.acc (s.pc,v,t)

variable {s : Active} {fuel m : ℕ} {v : File Bus} {t : Tile}

theorem strict (ok : discover s fuel m = some (v,t)) :
    t.count = m+1 ∧
    (submission fuel t).foldl (acceptPacket pairedCode pairedMatch) (some s) =
      some (finish s v t) := by
  obtain ⟨pc,f,a⟩ := s
  cases pc with
  | none => contradiction
  | some l =>
    simp only [discover] at ok
    cases first : Replay.Batch.loop pairedCode pairedMatch 0 l fuel l f with
    | none => rw [first] at ok; contradiction
    | some p =>
      obtain ⟨w,bs⟩ := p
      rw [first] at ok
      have test : Replay.Batch.check pairedCode pairedMatch fuel m l f (Replay.Batch.predict f w) =
          some (v,t) := ok
      obtain ⟨size,pass⟩ := read_produced_cycle test
      have readBack : readTile pairedCode pairedMatch l f t (.cycle fuel) =
          some (some l,v) := by
        have count : t.count = m+1 := size
        rw [readTile,count]
        simp only [first]
        exact pass
      refine ⟨size,?_⟩
      rewrite [submission,List.foldl_cons,List.foldl_nil,acceptPacket,readBack,Option.map_some]
      rfl

theorem clock (s : Active) (v : File Bus) (t : Tile) :
    (finish s v t).acc.steps = s.acc.steps + t.ticks :=
  deposit_time s.acc (s.pc,v,t)

/-- Return to the same label with the live file, and recover the
entire edge at any offset in the cycle, including the sloping bands. -/
theorem live {I : Input} (entry : Aligned I s) (ok : discover s fuel m = some (v,t)) :
    Aligned I (finish s v t) ∧
    ∀ j < t.ticks, ∃ x,
      lookupPackets pairedCode pairedMatch s (submission fuel t) j = some x ∧
      CompiledAt I (s.acc.steps+j) x ∧
      t.wordAt j = some x.code ∧ (allCodes I)[s.acc.steps+j]? = some x.code := by
  have pass := (strict ok).2
  refine ⟨(entry.retry_sound (strict_retry pass)).1,?_⟩
  intro j lt
  have words : (submission fuel t).flatMap Packet.words = t.expand := by
    rewrite [submission,List.flatMap_singleton]; rfl
  have fits : j < ((submission fuel t).flatMap Packet.words).length := by
    rwa [words,Tile.length]
  obtain ⟨x,found,step,word⟩ := packet_lookup entry pass j fits
  obtain ⟨_,_,_,_,codes⟩ := packet_slice entry pass
  refine ⟨x,found,step,by rw [Tile.wordAt_eq,← words,word],?_⟩
  rw [← List.getElem?_drop,codes,List.getElem?_append_left fits,word]

end HasseCounting.Stack.SampleSweep.Segment.Witness.MiddleCycle
