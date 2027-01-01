import HasseWindowLedger
import HasseAffineRun

/-! Split individual observation into two complementary passes.
The initial run discovers the stop. A last incomplete pair of
blocks belongs to the first pass, even if it ends at halt. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Reissue
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Select the second block of each complete pair. -/
def alternate (start width : ℕ) : ℕ → Issued.Ranges
  | 0 => []
  | n+1 => (start+width,start+2*width) :: alternate (start+2*width) width n

theorem alternate_spaced (start width pairs stop : ℕ) (pos : 0 < width)
    (fits : start + pairs * (2*width) ≤ stop) :
    Issued.Spaced (start+width) stop (alternate start width pairs) := by
  induction pairs generalizing start with
  | zero => exact True.intro
  | succ n ih =>
    rw [Nat.succ_mul] at fits
    have room : start + 2*width + n*(2*width) ≤ stop := by omega
    have tail := ih (start+2*width) room
    rw [alternate,Issued.Spaced]
    exact ⟨le_rfl,by omega,by omega,tail.weaken (by omega)⟩

def splitRun (I : Input) (depth other w : ℕ) :=
  let stop := (runToHalt I depth charge 0).acc
  let ds := alternate 0 (w+1) (stop / (2*(w+1)))
  (ledger I depth stop ds,replay I other stop ds)

/-- Neither a time, a log nor a coverage assertion is an input.
Both cursors halt with the count. At each compiled step exactly
one pass reads its word, and neither can return a different word. -/
theorem split_complete (I : Input) (depth other lookup w : ℕ) :
    let r := splitRun I depth other w
    r.1.1.state.pc = none ∧ r.2.1.state.pc = none ∧
    memory r.1.1.state.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
    memory r.2.1.state.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
    ∀ i, i < pairedTicks I →
      ∃ x, inspectAt I lookup i = some x ∧ CompiledAt I i x ∧
        (Reads r.1.2 i x.code ↔ ¬ Reads r.2.2 i x.code) ∧
        ∀ z, (Reads r.1.2 i z ∨ Reads r.2.2 i z) ↔ x.code = z := by
  dsimp only [splitRun]
  rw [(run_time I depth).2.1]
  let t := pairedTicks I
  let ds := alternate 0 (w+1) (t / (2*(w+1)))
  have fits : 0 + t / (2*(w+1)) * (2*(w+1)) ≤ t := by
    rw [Nat.zero_add]
    exact Nat.div_mul_le_self _ _
  have order : Issued.Spaced 0 t ds :=
    (alternate_spaced 0 (w+1) _ t (Nat.succ_pos w) fits).weaken (Nat.zero_le _)
  have finish {q : Checkpoint I} (time : q.state.acc.steps = t) :
      q.state.pc = none ∧ memory q.state.stacks 0 = slots [] [] [] (encodeCount (count I)) := by
    have halt := q.valid.halt_iff.mpr (time.trans (paired_log I).2.symm)
    exact ⟨halt,(q.valid.counts.done halt).1⟩
  have a := finish (q := (ledger I depth t ds).1) (ledger_spec I depth t ds le_rfl order).1
  have b := finish (q := (replay I other t ds).1) (replay_spec I other t ds le_rfl order).1
  exact ⟨a.1,b.1,a.2,b.2,ledger_partition I depth other lookup t ds le_rfl order⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.Reissue
