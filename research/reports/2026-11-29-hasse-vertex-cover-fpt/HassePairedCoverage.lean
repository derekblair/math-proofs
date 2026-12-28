import HasseIssuedRanges
import HasseEventHalt
import HassePairedFront

/-! The selected events may lie inside the ordinary observation
windows. Count their union and characterize when every compiled
instruction is represented. The ranges must come from the observer. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {I : Input} {keep : ℕ → Bool}

def coverage (p : Recorder I keep) (xs : Issued.Ranges) :=
  Issued.count p.finish.1.acc.steps (Issued.includeEvents xs p.finish.2.2)

theorem coverage_exact (p : Recorder I keep) (xs : Issued.Ranges) {n : ℕ}
    (ok : p.coverage xs = some n) :
    ∃ s : Finset ℕ, s ⊆ Finset.range (pairedTicks I) ∧ s.card = n ∧
      ∀ i, i ∈ s ↔ Issued.Contains xs i ∨
        ∃ z, (allCodes I)[i]? = some z ∧ keep z = true := by
  rw [coverage,p.finish_spec.2.2.1] at ok
  obtain ⟨s,bounds,size,mem⟩ := Issued.count_exact ok
  refine ⟨s,bounds,size,?_⟩
  intro i
  rw [mem,Issued.include_iff]
  simp only [p.finish_mem,(capture_all I).1]

/-- If the union is short, at least one unselected compiled transition
lies outside all supplied windows. The choice of lookup depth is free. -/
theorem coverage_full (p : Recorder I keep) (xs : Issued.Ranges) (depth : ℕ) {n : ℕ}
    (ok : p.coverage xs = some n) :
    n = pairedTicks I ↔ ∀ i < pairedTicks I, ∃ x,
      inspectAt I depth i = some x ∧ CompiledAt I i x ∧
        (Issued.Contains xs i ∨ keep x.code = true) := by
  rw [coverage,p.finish_spec.2.2.1] at ok
  rw [Issued.count_full ok]
  constructor
  · intro all i lt
    obtain ⟨x,hit,step,word⟩ := inspect_compiled I depth i lt
    refine ⟨x,hit,step,?_⟩
    have h := all i lt
    rw [Issued.include_iff] at h
    simp only [p.finish_mem,(capture_all I).1,word,Option.some.injEq] at h
    rcases h with inRange | ⟨z,e,hz⟩
    · exact Or.inl inRange
    · exact Or.inr (by rw [e]; exact hz)
  · intro all i lt
    obtain ⟨x,hit,_,found⟩ := all i lt
    obtain ⟨y,other,_,word⟩ := inspect_compiled I depth i lt
    have same : x = y := Option.some.inj (hit.symm.trans other)
    subst y
    rw [Issued.include_iff]
    rcases found with h | h
    · exact Or.inl h
    · refine Or.inr ⟨x.code,?_⟩
      rw [p.finish_mem,(capture_all I).1]
      exact ⟨word,h⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
