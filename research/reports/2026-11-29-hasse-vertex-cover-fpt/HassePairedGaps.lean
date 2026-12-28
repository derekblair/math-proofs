import HasseGapReplay
import HasseGapSelection
import HassePairedCoverage

/-! Reissue selected gaps of a reached prefix, including a prefix
ending at the first halt. Selected events are taken from the current
journal, so future events cannot affect the answer. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {keep : ℕ → Bool}

def covered (p : Recorder I keep) (xs : Issued.Ranges) :=
  Issued.includeEvents xs p.rev

def missing (p : Recorder I keep) (xs : Issued.Ranges) :=
  Issued.gaps p.state.acc.steps (p.covered xs)

def refill (p : Recorder I keep) (xs : Issued.Ranges) (depth : ℕ) (f : ℕ × ℕ → Bool) :=
  Reissue.replay I depth p.state.acc.steps ((p.missing xs).filter f)

theorem covered_iff (p : Recorder I keep) (xs : Issued.Ranges) {i z : ℕ}
    (lt : i < p.state.acc.steps) (word : (allCodes I)[i]? = some z) :
    Issued.Contains (p.covered xs) i ↔ Issued.Contains xs i ∨ keep z = true := by
  have event (v : ℕ) : (i,v) ∈ p.rev ↔ z = v ∧ keep v = true := by
    rw [← List.mem_reverse,p.recorded,(capture_all I).1]
    have eq := mem_marked keep 0 i v ((allCodes I).take p.state.acc.steps)
    rwa [Nat.zero_add,List.getElem?_take_of_lt lt,word,Option.some.injEq] at eq
  rw [covered,Issued.include_iff]
  simp [event]

private theorem same_config {s t : Active} (a : Aligned I s) (b : Aligned I t)
    (time : s.acc.steps = t.acc.steps) :
    cfg s.pc (memory s.stacks 0) = cfg t.pc (memory t.stacks 0) := by
  have left := a.remaining
  have right := b.remaining
  rw [time] at left
  cases e : (pairedLog I).drop t.acc.steps with
  | nil =>
    rw [e,Replay.Linked] at left right
    exact left.trans right.symm
  | cons x xs =>
    rw [e,Replay.Linked] at left right
    exact left.1.symm.trans right.1

/-- Both executions end with the same label and all the same stacks.
The schedule is recovered from the actual starts and issued lengths.
It is independent of the search depth used between these windows. -/
theorem refill_spec (p : Recorder I keep) (xs : Issued.Ranges) (depth : ℕ) (f : ℕ × ℕ → Bool)
    {n : ℕ} (ok : Issued.count p.state.acc.steps (p.covered xs) = some n) :
    let r := p.refill xs depth f
    r.1.state.acc.steps = p.state.acc.steps ∧
      cfg r.1.state.pc (memory r.1.state.stacks 0) = cfg p.state.pc (memory p.state.stacks 0) ∧
      Reissue.spans r.2 = (p.missing xs).filter f ∧
      r.2 = Reissue.slices I ((p.missing xs).filter f) := by
  have fits := p.valid.path.le.trans_eq (paired_log I).2
  have order : Issued.Spaced 0 p.state.acc.steps ((p.missing xs).filter f) :=
    (Issued.gaps_exact ok).1.select f
  obtain ⟨time,out⟩ := Reissue.replay_spec I depth _ _ fits order
  refine ⟨time,same_config (p.refill xs depth f).1.valid p.valid.path time,?_,out⟩
  change Reissue.spans (Reissue.replay I depth p.state.acc.steps ((p.missing xs).filter f)).2 = _
  rw [out,Reissue.spans_slices I fits order]

/-- Pointwise residual coverage after reissue. The exact compiled
instruction is supplied at any requested search depth. -/
theorem refill_residual (p : Recorder I keep) (xs : Issued.Ranges) (depth other : ℕ)
    (f : ℕ × ℕ → Bool) {n : ℕ}
    (ok : Issued.count p.state.acc.steps (p.covered xs) = some n)
    (i : ℕ) (lt : i < p.state.acc.steps) :
    ∃ x, inspectAt I other i = some x ∧ CompiledAt I i x ∧
      (Issued.Contains ((p.missing xs).filter fun r => !f r) i ↔
        ¬ (Issued.Contains xs i ∨ keep x.code = true ∨
          Reissue.Reads (p.refill xs depth f).2 i x.code)) := by
  obtain ⟨x,hit,step,word⟩ := inspect_compiled I other i
    (lt.trans_le (p.valid.path.le.trans_eq (paired_log I).2))
  obtain ⟨order,mem⟩ := Issued.gaps_exact ok
  have out := (p.refill_spec xs depth f ok).2.2.2
  refine ⟨x,hit,step,?_⟩
  rw [out,Reissue.reads_slices,missing,order.deferred,mem,p.covered_iff xs lt word]
  rw [and_iff_right lt,and_iff_left word]
  simp only [not_or,and_assoc]

/-- Select every gap. A returned word occurs precisely at an earlier
position outside the supplied windows and not selected by the journal. -/
theorem refill_all (p : Recorder I keep) (xs : Issued.Ranges) (depth : ℕ) {n : ℕ}
    (ok : Issued.count p.state.acc.steps (p.covered xs) = some n) (i z : ℕ) :
    Reissue.Reads (p.refill xs depth (Issued.short p.state.acc.steps)).2 i z ↔
      i < p.state.acc.steps ∧ ¬ Issued.Contains xs i ∧ keep z = false ∧
        (allCodes I)[i]? = some z := by
  obtain ⟨order,mem⟩ := Issued.gaps_exact ok
  have out := (p.refill_spec xs depth (Issued.short p.state.acc.steps) ok).2.2.2
  rw [out,Reissue.reads_slices,missing,order.all_short le_rfl,mem]
  constructor
  · rintro ⟨⟨lt,miss⟩,word⟩
    rw [p.covered_iff xs lt word,not_or] at miss
    exact ⟨lt,miss.1,Bool.eq_false_iff.mpr miss.2,word⟩
  · rintro ⟨lt,miss,skip,word⟩
    refine ⟨⟨lt,?_⟩,word⟩
    rw [p.covered_iff xs lt word]
    simp [miss,skip]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
