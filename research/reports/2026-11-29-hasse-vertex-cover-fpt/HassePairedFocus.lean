import HasseAffineWindow
import HasseActionRun
import HasseStepSelect

/-! An absolute address counts transitions from the input header.
Only the prefix may use checked jumps. Issue each selected instruction
once at its live label, including the transition into halt. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev PairedShot := Shot Bus (Label pairedBody.Lbl)
abbrev Active := MachineState Tally

def origin (I : Input) : Active := ⟨some .header,boot I,Tally.start⟩

abbrev Aligned (I : Input) (s : Active) :=
  OnLog pairedCode (pairedLog I) (slots [] [] [] (encodeCount (count I))) s

theorem aligned_start (I : Input) : Aligned I (origin I) := by
  have full := (paired_log I).1
  rw [← boot_eq I] at full
  exact ⟨full,count_start I⟩

variable {A : Type}

def inspectRange (I : Input) (depth start len : ℕ) (see : A → PairedShot → A) (a : A) :=
  focusRange pairedCode pairedMatch depth start len see (origin I) a

theorem inspect_range (I : Input) (depth start len : ℕ)
    (see : A → PairedShot → A) (f : A → PairedEdge → A)
    (agree : ∀ b l v, see b (expose pairedCode l v) = f b (expose pairedCode l v).edge)
    (a : A) :
    let r := inspectRange I depth start len see a
    Aligned I r.1 ∧ r.1.acc.steps = min (start+len) (pairedTicks I) ∧
      r.2 = (((pairedLog I).drop start).take len).foldl f a := by
  obtain ⟨ok,time,out⟩ := (aligned_start I).focusRange pairedMatch depth start len see f agree a
  have zero : (origin I).acc.steps = 0 := rfl
  rw [zero,Nat.zero_add,(paired_log I).2] at time
  rw [zero,Nat.zero_add] at out
  exact ⟨ok,time,out⟩

/-- Neither this query nor its callback expands a bit run. -/
def inspectAt (I : Input) (depth j : ℕ) : Option PairedShot :=
  (inspectRange I depth j 1 (fun _ x => some x) none).2

theorem inspect_at (I : Input) (depth j : ℕ) :
    (inspectAt I depth j).map Shot.edge = (watchOne I j).1.2.2 := by
  rw [(watch_one I j).2.1]
  let s := travel pairedCode pairedMatch depth j (origin I)
  have ok : Aligned I s := ((aligned_start I).travel pairedMatch depth j).1
  have cut : (pairedLog I).drop s.acc.steps = (pairedLog I).drop j := by
    have eq := (aligned_start I).after_travel pairedMatch depth j
    change (pairedLog I).drop s.acc.steps = (pairedLog I).drop (0+j) at eq
    rwa [Nat.zero_add] at eq
  change (direct pairedCode (fun _ x => some x) 1 s none).2.map Shot.edge = _
  rw [← List.head?_drop,← cut]
  obtain ⟨pc,v,a⟩ := s
  cases pc with
  | none =>
    have done := ok.halt_iff.mp rfl
    rewrite [done,List.drop_eq_nil_of_le le_rfl]; rfl
  | some l =>
    obtain ⟨_,head⟩ := ok.expose
    change some (expose pairedCode l v).edge = ((pairedLog I).drop a.steps).head?
    rewrite [head]; rfl

end HasseCounting.Stack.SampleSweep.Segment.Witness
