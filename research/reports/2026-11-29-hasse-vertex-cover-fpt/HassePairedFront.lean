import HasseStepPassage
import HassePairedQueries

/-! Every position of the paired log has a compiled step on the
least stack prefixes that reproduce its action word at its label.
The same prefixes work even when the position lies inside a constant
span of the recorded execution. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def CompiledAt (I : Input) (j : ℕ) (x : PairedShot) : Prop :=
  let ds := x.result.2.2
  let r := frontStep pairedCode x.label ds
  (pairedLog I)[j]? = some x.edge ∧
  Turing.TM2.step (fun l => compile (pairedCode l)) x.edge.1 = some x.edge.2 ∧
  r.l = x.edge.2.l ∧
  Replay.Actions.stamp (pairedCode x.label) (front ds) = x.code ∧
  (∀ u, Replay.Actions.stamp (pairedCode x.label) u = x.code → Covers u ds) ∧
  SplitAt x.edge.1.stk (front ds) (suffixes x.edge.1.stk ds) ∧
  SplitAt x.edge.2.stk r.stk (suffixes x.edge.1.stk ds)

private theorem at_exposed (I : Input) (j : ℕ) (l : Label pairedBody.Lbl) (v : File Bus)
    (hit : (pairedLog I)[j]? = some (expose pairedCode l v).edge) :
    CompiledAt I j (expose pairedCode l v) := by
  let x := expose pairedCode l v
  let ds := x.result.2.2
  have eff : Effect (pairedCode l) x.edge.1.stk x.edge.2.stk x.edge.2.l ds :=
    compiledWrite_effect pairedCode l v
  obtain ⟨pc,path,src,dst⟩ := eff.compiled (P := pairedCode) (l := l)
  have word : Replay.Actions.stamp (pairedCode l) (front ds) = x.code := by
    rw [Replay.Actions.stamp,path] <;> rfl
  refine ⟨hit,(expose_step pairedCode l v).1,pc,word,?_,src,dst⟩
  intro u same
  have eq := ((Replay.Actions.stamp_exact (pairedCode l) u (front ds)).mp
    (same.trans word.symm)).1
  rw [path] at eq
  change Covers u ds
  rw [← eq]
  exact covers_actions (pairedCode l) u

private theorem issued_or_absent (I : Input) (depth j : ℕ) :
    inspectAt I depth j = none ∨
      ∃ l v, inspectAt I depth j = some (expose pairedCode l v) := by
  let s := travel pairedCode pairedMatch depth j (origin I)
  let see := fun (_ : Option PairedShot) (x : PairedShot) => some x
  change (direct pairedCode see 1 s none).2 = none ∨
    ∃ l v, (direct pairedCode see 1 s none).2 = some (expose pairedCode l v)
  obtain ⟨pc,v,a⟩ := s
  cases pc with
  | none => exact Or.inl rfl
  | some l => exact Or.inr ⟨l,v,rfl⟩

theorem inspect_compiled (I : Input) (depth j : ℕ) (lt : j < pairedTicks I) :
    ∃ x, inspectAt I depth j = some x ∧ CompiledAt I j x ∧
      (allCodes I)[j]? = some x.code := by
  have hit := (inspect_at I depth j).trans (watch_one I j).2.1
  rcases issued_or_absent I depth j with miss | ⟨l,v,ok⟩
  · rw [miss] at hit
    have late : (pairedLog I).length ≤ j := List.getElem?_eq_none_iff.mp hit.symm
    rw [(paired_log I).2] at late
    exact (not_le.mpr lt late).elim
  · rw [ok] at hit
    have edge : (pairedLog I)[j]? = some (expose pairedCode l v).edge := hit.symm
    refine ⟨_,ok,at_exposed I j l v edge,?_⟩
    rw [allCodes,codes,List.getElem?_map,edge,Option.map_some,(expose_step pairedCode l v).2.2]

theorem Passage.inspect {I : Input} {keep : ℕ → Bool} {p : Recorder I keep}
    (a : Passage p) (depth j : ℕ) (hit : p.state.acc.steps+j < a.next.state.acc.steps) :
    ∃ x, inspectAt I depth (p.state.acc.steps+j) = some x ∧
      CompiledAt I (p.state.acc.steps+j) x ∧ (a.parts.flatMap Strip.words)[j]? = some x.code := by
  have lt := hit.trans_le (a.next.valid.path.le.trans_eq (paired_log I).2)
  rw [a.at_step j hit,(capture_all I).1]
  exact inspect_compiled I depth _ lt

theorem empty_compiled (depth j : ℕ) (lt : j < 54806021878359603266699481585837885) :
    let I := Points.antichain 0
    ∃ x, inspectAt I depth j = some x ∧ CompiledAt I j x ∧ (allCodes I)[j]? = some x.code := by
  let I := Points.antichain 0
  have time : pairedTicks I = pairedMinimum := (paired_minimum I).2.mpr rfl
  exact inspect_compiled I depth j (by rw [time]; exact lt)

end HasseCounting.Stack.SampleSweep.Segment.Witness
