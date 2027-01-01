import HasseWordReplay
import HassePairedWordRuns

/-! Resume the paired observer from a supplied string of action words.
The replay has only one kind of instruction, even inside interpolation.
Acceptance through halt characterizes the entire chronological suffix. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {keep : ℕ → Bool}

private theorem track_supply (p : Recorder I keep) (zs : List ℕ) {u : Active}
    (ok : supply pairedCode zs p.state = some u) :
    Replay.Batch.Tracks pairedCode (pairedLog I) (slots [] [] [] (encodeCount (count I))) keep u
      ((Replay.Batch.marked keep p.state.acc.steps zs).reverse ++ p.rev) := by
  obtain ⟨valid,time,words⟩ := p.valid.path.supply ok
  have eq := p.valid.order
  rw [words,marked_append,time] at eq
  refine ⟨valid,?_⟩
  rw [List.reverse_append,List.reverse_reverse,List.append_assoc]
  exact eq

def Recorder.feed (p : Recorder I keep) (zs : List ℕ) : Option (Recorder I keep) :=
  match h : supply pairedCode zs p.state with
  | none => none
  | some u => some ⟨u,(Replay.Batch.marked keep p.state.acc.steps zs).reverse ++ p.rev,track_supply p zs h⟩

theorem Recorder.feed_spec {p q : Recorder I keep} {zs : List ℕ}
    (ok : p.feed zs = some q) :
    p.state.acc.steps + zs.length = q.state.acc.steps ∧
    (allCodes I).drop p.state.acc.steps = zs ++ (allCodes I).drop q.state.acc.steps := by
  unfold Recorder.feed at ok
  split at ok
  · contradiction
  · rename_i h
    cases ok
    have spec := (p.valid.path.supply h).2
    simp only [allCodes,codes,List.map_drop] at spec ⊢
    exact spec

theorem Recorder.through_halt (p : Recorder I keep) (zs : List ℕ) :
    (∃ q, p.feed zs = some q ∧ q.state.pc = none) ↔
      zs = (walkPaired I capture []).1.2.reverse.drop p.state.acc.steps := by
  rw [(capture_all I).1]
  constructor
  · rintro ⟨q,ok,halt⟩
    have split := (Recorder.feed_spec ok).2
    have last := q.valid.path.halt_iff.mp halt
    rw [last,(paired_log I).2,List.drop_eq_nil_of_le (capture_all I).2.le,
      List.append_nil] at split
    exact split.symm
  · intro eq
    obtain ⟨u,ok,halt⟩ := p.valid.path.supply_all
    let ws := ((pairedLog I).drop p.state.acc.steps).map (Replay.Actions.edgeStamp pairedCode)
    let q : Recorder I keep :=
      ⟨u,(Replay.Batch.marked keep p.state.acc.steps ws).reverse ++ p.rev,track_supply p ws ok⟩
    refine ⟨q,?_,halt⟩
    rw [eq,allCodes,codes,← List.map_drop]
    unfold Recorder.feed
    split
    · rename_i h
      rw [h] at ok
      cases ok
    · rename_i h
      have same := Option.some.inj (h.symm.trans ok)
      cases same
      rfl

/-- The same test at the header. The successful run computes the
actual count, time and maximal-run count from the supplied steps. -/
theorem paired_supply (I : Input) (keep : ℕ → Bool) (zs : List ℕ) :
    (∃ q, (Recorder.start I keep).feed zs = some q ∧ q.state.pc = none ∧
      memory q.state.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      q.state.acc.steps = pairedTicks I ∧
      q.state.acc.runs = (walkPaired I countRuns WordRuns.start).1.2) ↔
    zs = (walkPaired I capture []).1.2.reverse := by
  let p := Recorder.start I keep
  have spec := p.through_halt zs
  rw [show p.state.acc.steps = 0 from rfl,List.drop_zero] at spec
  constructor
  · rintro ⟨q,ok,halt,_⟩
    exact spec.mp ⟨q,ok,halt⟩
  · intro same
    obtain ⟨q,ok,halt⟩ := spec.mpr same
    have time := q.valid.path.halt_iff.mp halt
    exact ⟨q,ok,halt,(q.valid.path.counts.done halt).1,time.trans (paired_log I).2,
      runs_halt q.valid.path halt⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
