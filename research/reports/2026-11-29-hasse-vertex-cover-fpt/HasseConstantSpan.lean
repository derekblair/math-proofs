import HasseStepPassage

/-! Check a proposed constant span directly at the current label.
Require the exact length, a return to that label, and a word that
does not need an individual event. There is no fallback on failure. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Passage
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {I : Input} {keep : ℕ → Bool}

private def accept (p : Recorder I keep) (r : Jump Bus (Label pairedBody.Lbl))
    (path : Follows pairedCode p.state.pc (memory p.state.stacks 0)
      r.1 (memory r.2.1 0) r.2.2.expand)
    (quiet : r.2.2.quiet keep = true) (len z : ℕ) (flat : r.2.2.expand = List.replicate len z) :
    Passage p :=
  let q : Recorder I keep := ⟨Replay.Batch.deposit p.state.acc r,p.rev,p.valid.skip (r := r) path quiet⟩
  ⟨q,[.repeated len z],by
    obtain ⟨tail,split,rest⟩ := path.cut p.valid.path.remaining
    have eq := (rest.unique q.valid.path.remaining rfl rfl).1
    rw [eq,flat] at split
    rw [List.flatMap_singleton,Strip.words]
    simp only [allCodes,codes,List.map_drop] at split ⊢
    exact split⟩

def constant (p : Recorder I keep) (len : ℕ) : Option (Passage p) :=
  match pc : p.state.pc with
  | none => none
  | some l =>
    match h : many pairedCode pairedMatch 0 l p.state.stacks ⟨len,0⟩ with
    | none => none
    | some r =>
      let tile := Tile.mk [r.2.2] 1
      if ok : tile.quiet keep = true ∧ r.2.2.1.size 0 = len then
        have flat : tile.expand = List.replicate len r.2.2.2 := by
          change (([0] : List ℕ).flatMap fun i => Replay.Batch.expand i [r.2.2]) = _
          simp only [List.flatMap_singleton,Replay.Batch.expand,ok.2]
        have path : Follows pairedCode p.state.pc (memory p.state.stacks 0)
            r.1 (memory r.2.1 0) tile.expand := by
          rw [pc,flat,← ok.2]
          exact many_ok h 0 le_rfl
        some (accept p (r.1,r.2.1,tile) path ok.1 len r.2.2.2 flat)
      else none

/-- A successful repeated instruction of the requested length suffices.
The selector only needs to skip this word. -/
theorem constant_of_many {p : Recorder I keep} {l : Label pairedBody.Lbl}
    {n z : ℕ} {v : File Bus} (pc : p.state.pc = some l)
    (hit : many pairedCode pairedMatch 0 l p.state.stacks ⟨n,0⟩ =
      some (some l,v,⟨n,0⟩,z)) (quiet : keep z = false) :
    ∃ a, constant p n = some a ∧ a.parts = [.repeated n z] := by
  unfold constant
  split
  · rename_i stop
    rw [pc] at stop
    contradiction
  · rename_i j atPC
    have eq := Option.some.inj (atPC.symm.trans pc)
    subst j
    split
    · rename_i miss
      rw [hit] at miss
      contradiction
    · rename_i r found
      have same := Option.some.inj (found.symm.trans hit)
      subst r
      have ok : (Tile.mk [(⟨n,0⟩,z)] 1).quiet keep = true ∧ (Span.mk n 0).size 0 = n := by
        simp [Tile.quiet,quiet,Span.size,Span.val]
      dsimp only
      rw [dite_eq_left ok]
      exact ⟨_,rfl,rfl⟩

/-- Retain all low columns, the four highest columns in each
direction and the two empty tests. The two middles are checked
independently. A rewind reads the new accumulator. -/
def scans (p : Recorder I keep) (width low : ℕ) : Option (Passage p) := do
  let n := width-low-4
  let a := issue p low
  let b ← constant a.next n
  let c := issue b.next 9
  let d ← constant c.next n
  let e := issue d.next (low+1)
  return a.append (b.append (c.append (d.append e)))

/-- Observe the first dispatch through the return to that label.
The next factor test belongs to the following row. -/
def firstRow (p : Recorder I keep) (width low : ℕ) (div : Bool) : Option (Passage p) := do
  let a := issue p 1
  let b ← scans a.next width low
  if div then
    let c ← scans b.next width low
    return a.append (b.append c)
  else
    return a.append b

/-- The last successful factor dispatch, the scans of that row,
then the failed dispatch. The driver checks the boundaries. -/
def lastRow (p : Recorder I keep) (width low : ℕ) (div : Bool) : Option (Passage p) := do
  let a := issue p 1
  let b ← scans a.next width low
  if div then
    let c ← scans b.next width low
    return a.append (b.append (c.append (issue c.next 1)))
  else
    return a.append (b.append (issue b.next 1))

end HasseCounting.Stack.SampleSweep.Segment.Witness.Passage
