import URMRawIndex

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
/-- Read the marker with the borrowed edge timer. The ordered
output of the reader already has the form needed by stageMasks. -/
def shiftMarker (s : List Bool) (a : Supply) : List Bool × List Bool × Supply :=
  let v := Spindle.read a.timers.edges ⟨[],s⟩
  let k := { a.timers with edges := v.timer }
  (v.bits,false::home v.head,{a with timers := k})

theorem shiftMarker_eq (n m r p : ℕ) (t b s : List Bool) :
    shiftMarker s (ready n m r t b p) =
      (List.ofFn (Pulse.shift m s).1,(Pulse.shift m s).2,ready n m r t b p) := by
  have back := (HeadTape.draw_spec m ⟨[],s⟩).2.2.1
  simp only [shiftMarker,Spindle.read_eq,ready,kit,field_eq,home_eq,back,
    Pulse.shift,HeadTape.read_home] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.shiftMarker_eq
