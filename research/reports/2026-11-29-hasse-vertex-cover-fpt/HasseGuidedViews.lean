import HassePairedGuided
import HassePairedViews

/-! Run the independent packet reader and a view observer with
one producer. Each iteration shares the search result, including
the checked affine spans. The reader still uses its own stacks. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {l : Label pairedBody.Lbl} {v : File Bus} {a : Tally} {A : Type}

private theorem advance_aligned (depth : ℕ) (h : Aligned I ⟨some l,v,a⟩) :
    Aligned I (Replay.Batch.deposit a (offer pairedCode pairedMatch depth l v).2) := by
  rw [offer_eq]
  exact h.deposit (r := advance pairedCode pairedMatch depth l v)
    (advance_ok pairedCode pairedMatch depth l v).1

private theorem advance_less (depth : ℕ) (h : Aligned I ⟨some l,v,a⟩) :
    (pairedLog I).length - (Replay.Batch.deposit a (offer pairedCode pairedMatch depth l v).2).acc.steps <
      (pairedLog I).length - a.steps := by
  have bound : a.steps < (pairedLog I).length :=
    lt_of_le_of_ne h.le (fun e => by cases h.halt_iff.mpr e)
  have pos : 0 < (advance pairedCode pairedMatch depth l v).2.2.expand.length :=
    (advance_ok pairedCode pairedMatch depth l v).2
  rw [Tile.length] at pos
  rw [offer_eq,deposit_time]
  omega

def sendViews (I : Input) (depth : ℕ) (see : A → PairedView → A) :
    (s : Active) → Aligned I s → Option Active → A → (Active × Option Active) × A
  | ⟨none,w,b⟩, _, u, z => ((⟨none,w,b⟩,u),z)
  | ⟨some j,w,b⟩, h, u, z =>
    let y := offer pairedCode pairedMatch depth j w
    let x := viewTile pairedCode pairedMatch j w y.2.2.2 y.1
    sendViews I depth see (Replay.Batch.deposit b y.2) (advance_aligned depth h)
      (acceptPacket pairedCode pairedMatch u (y.1,y.2.2.2)) (see z x)
termination_by s _ _ _ => (pairedLog I).length - s.acc.steps
decreasing_by exact advance_less depth h

theorem send_views (depth : ℕ) (see : A → PairedView → A) :
    ∀ (s : Active) (h : Aligned I s) (u : Option Active) (z : A),
    sendViews I depth see s h u z =
      (sendPackets I depth s h u,
       (driveViews pairedCode pairedMatch depth see z s.pc s.stacks h.counts.finishes).acc)
  | ⟨none,w,b⟩, h, u, z => by
    dsimp only
    rw [sendViews,sendPackets,driveViews]
  | ⟨some j,w,b⟩, h, u, z => by
    let y := offer pairedCode pairedMatch depth j w
    let x := viewTile pairedCode pairedMatch j w y.2.2.2 y.1
    let next := Replay.Batch.deposit b y.2
    let reader := acceptPacket pairedCode pairedMatch u (y.1,y.2.2.2)
    dsimp only
    rw [sendViews,sendPackets,driveViews]
    exact send_views depth see next (advance_aligned depth h) reader (see z x)
termination_by s _ _ _ => (pairedLog I).length - s.acc.steps
decreasing_by exact advance_less depth h

def guidedViews (I : Input) (depth : ℕ) (see : A → PairedView → A) (z : A) :=
  sendViews I depth see (origin I) (aligned_start I) (some (origin I)) z

/-- Both returned results agree with their standalone executions.
There is no assumption on what the observer does with the views. -/
theorem guided_views (I : Input) (depth : ℕ) (see : A → PairedView → A) (z : A) :
    guidedViews I depth see z = (guidedPair I depth,(observeViews I depth see z).acc) :=
  send_views depth see (origin I) (aligned_start I) (some (origin I)) z

end HasseCounting.Stack.SampleSweep.Segment.Witness
