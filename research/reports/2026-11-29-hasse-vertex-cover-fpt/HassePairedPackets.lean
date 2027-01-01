import HasseGuidedWatch
import HassePairedTileReplay

/-! A clock-free producer and a strict consumer starting at the same
checkpoint. The consumer has no recovery branch on a rejected packet.
Only the proof assembles a list of all the packets. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {l : Label pairedBody.Lbl} {v : File Bus} {a : Tally}

private def proposal (depth : ℕ) (l : Label pairedBody.Lbl) (v : File Bus) :=
  offer pairedCode pairedMatch depth l v

private theorem next_valid (depth : ℕ) (h : Aligned I ⟨some l,v,a⟩) :
    Aligned I (Replay.Batch.deposit a (proposal depth l v).2) := by
  rw [proposal,offer_eq]
  exact h.deposit (r := advance pairedCode pairedMatch depth l v) (advance_ok pairedCode pairedMatch depth l v).1

private theorem fewer (depth : ℕ) (h : Aligned I ⟨some l,v,a⟩) :
    (pairedLog I).length - (Replay.Batch.deposit a (proposal depth l v).2).acc.steps <
      (pairedLog I).length - a.steps := by
  have bound : a.steps < (pairedLog I).length :=
    lt_of_le_of_ne h.le (fun e => by cases h.halt_iff.mpr e)
  have pos : 0 < (advance pairedCode pairedMatch depth l v).2.2.expand.length :=
    (advance_ok pairedCode pairedMatch depth l v).2
  rw [Tile.length] at pos
  rw [proposal,offer_eq,deposit_time]
  omega

def sendPackets (I : Input) (depth : ℕ) :
    (s : Active) → Aligned I s → Option Active → Active × Option Active
  | ⟨none,w,b⟩, _, u => (⟨none,w,b⟩,u)
  | ⟨some j,w,b⟩, h, u =>
    let y := proposal depth j w
    sendPackets I depth (Replay.Batch.deposit b y.2) (next_valid depth h)
      (acceptPacket pairedCode pairedMatch u (y.1,y.2.2.2))
termination_by s _ _ => (pairedLog I).length - s.acc.steps
decreasing_by exact fewer depth h

/-- The second execution agrees even on the compressed file and
tally. This statement also applies to an already halted checkpoint. -/
theorem send_packets (depth : ℕ) (s : Active) (h : Aligned I s) :
    let r := sendPackets I depth s h (some s)
    r.1.pc = none ∧ r.2 = some r.1 ∧ Aligned I r.1 ∧
      ∃ xs : List Packet, xs.foldl (acceptPacket pairedCode pairedMatch) (some s) = some r.1 := by
  obtain ⟨pc,w,b⟩ := s
  cases pc with
  | none =>
    rw [sendPackets]
    exact ⟨rfl,rfl,h,[],rfl⟩
  | some j =>
    let y := proposal depth j w
    let x : Packet := (y.1,y.2.2.2)
    let next := Replay.Batch.deposit b y.2
    have step : acceptPacket pairedCode pairedMatch (some ⟨some j,w,b⟩) x = some next :=
      offer_accept pairedCode pairedMatch depth j w b
    obtain ⟨halt,same,valid,xs,pass⟩ := send_packets depth next (next_valid depth h)
    rw [sendPackets]
    change (let r := sendPackets I depth next (next_valid depth h)
              (acceptPacket pairedCode pairedMatch (some ⟨some j,w,b⟩) x)
            r.1.pc = none ∧ r.2 = some r.1 ∧ Aligned I r.1 ∧
              ∃ zs : List Packet, zs.foldl (acceptPacket pairedCode pairedMatch)
                (some ⟨some j,w,b⟩) = some r.1)
    rw [step]
    exact ⟨halt,same,valid,x :: xs,by rw [List.foldl_cons,step]; exact pass⟩
termination_by (pairedLog I).length - s.acc.steps
decreasing_by exact fewer depth h

def guidedPair (I : Input) (depth : ℕ) :=
  sendPackets I depth (origin I) (aligned_start I) (some (origin I))

end HasseCounting.Stack.SampleSweep.Segment.Witness
