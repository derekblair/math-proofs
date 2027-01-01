import URMSpindlePickTurn
import URMNeedleSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open Memory.Frame (marks marks_succ)
open HeadTape (Cursor)

/-- Values of the clock bits are irrelevant, even if the source
runs out before the field ends. -/
theorem cut_clock (u : List Bool) (h : Cursor) (k x : List Bool) (p : ℕ) :
    cut u h k x p = cut (marks u.length) h k x p := by
  induction u generalizing h k x p with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons,marks_succ,cut,cut]
    exact ih _ _ _ _

theorem read_lengths (s : State) (ok : armed s) (e : s.saved.live = []) :
    let z := (run s).1
    z.saved.live.length ≤ s.timer.live.length ∧
      z.renewed.live.length = s.timer.live.length := by
  have h := (reuse s ok).2.1
  rw [takeField,cut_clock] at h
  change observe (run s).1 = takeField (marks s.timer.live.length) (cursor s) at h
  rw [field_eq] at h
  have a := congrArg (fun v : Slice => v.head.saved.length) h
  have b := congrArg (fun v : Slice => v.timer.length) h
  have bound := (HeadTape.draw_spec s.timer.live.length (cursor s)).2.2.2
  change _ ≤ s.saved.live.length+s.timer.live.length at bound
  rw [e,List.length_nil,zero_add] at bound
  exact ⟨a.le.trans bound,b.trans (Extent.marks_length _)⟩

/-- The socket copy is disposable. Drain both the saved prefix
and the renewed timer. Keep the ordered score and unread suffix. -/
def extractField (s : State) : State × ℕ :=
  let z := Needle.execute s
  let a := drain z.1.saved
  let b := drain z.1.renewed
  ({z.1 with saved := a.1,renewed := b.1},z.2+a.2+b.2)

def released (s : State) :=
  cleared s ∧ s.saved.live = [] ∧ s.renewed.live = []

theorem extract_spec (s : State) (ok : armed s) (e : s.saved.live = []) :
    let z := extractField s
    let w := read s.timer.live (cursor s)
    released z.1 ∧ z.1.ordered.live = w.bits ∧ z.1.source.live = w.head.src ∧
      z.2 ≤ 23*s.timer.live.length+4 ∧
      footprint z.1 ≤ footprint s+4*s.timer.live.length := by
  obtain ⟨clean,data,cost⟩ := reuse s ok
  rw [← read_eq] at data
  obtain ⟨saved,a,h⟩ := drain_eq (run s).1.saved
  obtain ⟨renewed,b,k⟩ := drain_eq (run s).1.renewed
  obtain ⟨u,v⟩ := read_lengths s ok e
  simp only [extractField,Needle.execute_eq]
  refine ⟨⟨clean,saved,renewed⟩,congrArg Slice.bits data,
    congrArg (fun x : Slice => x.head.src) data,?_,?_⟩
  · simp only [a,b]
    omega
  · have space := reuse_space s ok (remaining s)
    rw [trace_end (run_trace s)] at space
    simpa only [footprint,h,k] using space

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.cut_clock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.read_lengths
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.extract_spec
