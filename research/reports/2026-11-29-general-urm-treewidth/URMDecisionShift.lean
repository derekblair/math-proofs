import URMDecisionSeed
import URMSpindleExact

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open HeadTape (draw)
open Memory.Frame (marks)
open Forest.Stream.Returns (putBit)

/-- Read one position per edge mark. Turn the saved bits back onto
the same source head before prepending the new zero. -/
def advance (s : List Bool) (a : Supply) : (List Bool × List Bool × Supply) × ℕ :=
  let z := Spindle.run (Spindle.initial a.timers.edges ⟨[],s⟩)
  let u := Spindle.turn z.1.saved z.1.source
  let k := {a.timers with edges := z.1.renewed.live}
  ((z.1.ordered.live,(putBit false u.dst).live,{a with timers := k}),z.2+u.work+2)

theorem advance_eq (s : List Bool) (a : Supply) :
    (advance s a).1 = shiftMarker s a := by
  let z := Spindle.run (Spindle.initial a.timers.edges ⟨[],s⟩)
  have back : (Spindle.turn z.1.saved z.1.source).dst.live =
      home (Spindle.read a.timers.edges ⟨[],s⟩).head := by
    rw [home_eq]
    exact (Spindle.turn_eq z.1.saved z.1.source).2.1
  unfold z at back
  simp only [advance,putBit,back,shiftMarker] <;> rfl

/-- The saved stack contains exactly the actual marker bits read.
Padding neither saves a bit nor contributes to the rewind. -/
theorem saved_length (m : ℕ) (s : List Bool) :
    let z := Spindle.run (Spindle.initial (marks m) ⟨[],s⟩)
    z.1.saved.live.length + (m-s.length) = m := by
  have saved : (Spindle.run (Spindle.initial (marks m) ⟨[],s⟩)).1.saved.live =
      (draw m ⟨[],s⟩).2.saved :=
    congrArg (fun v : Slice => v.head.saved)
      ((Spindle.read_eq (marks m) ⟨[],s⟩).trans (field_eq m ⟨[],s⟩))
  have room := cursor_size m ⟨[],s⟩
  have rest : (pull m s).rest.length = s.length-m := fetch_length (Routing.raw m) s
  rw [(HeadTape.draw_spec m ⟨[],s⟩).2.1] at room
  simp only [rest,List.length_nil,zero_add] at room
  dsimp only
  rw [saved]
  omega

/-- Each missing position saves four units in the field machine
and five on the rewind. The final push always costs two. -/
theorem advance_work (n m r p : ℕ) (t b s : List Bool) :
    (advance s (ready n m r t b p)).2 + 9*(m-s.length) = 22*m+5 := by
  let z := Spindle.run (Spindle.initial (marks m) ⟨[],s⟩)
  have readFee : z.2+4*((marks m).length-s.length) = 17*(marks m).length+2 :=
    Spindle.exact_work (marks m) ⟨[],s⟩
  rw [Extent.marks_length] at readFee
  have turnFee := (Spindle.turn_eq z.1.saved z.1.source).2.2.1
  have size : z.1.saved.live.length + (m-s.length) = m := saved_length m s
  change z.2+(Spindle.turn z.1.saved z.1.source).work+2+9*(m-s.length) = 22*m+5
  omega

theorem advance_spec (n m r p : ℕ) (t b s : List Bool) :
    let z := advance s (ready n m r t b p)
    z.1 = (List.ofFn (Pulse.shift m s).1,(Pulse.shift m s).2,ready n m r t b p) ∧
      z.2 ≤ 24*m+5 := by
  refine ⟨(advance_eq s _).trans (shiftMarker_eq n m r p t b s),?_⟩
  have h := advance_work n m r p t b s
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.advance_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.saved_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.advance_work
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.advance_spec
