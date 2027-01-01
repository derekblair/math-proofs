import URMRoomDeck

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span
open Routing
open Memory.Frame (marks)
open HeadTape (Cursor draw contents)

/-- One independent pause in each elementary field reader. Count
the full six-head footprint even for a finished or unused field. -/
def sample (u : List Bool) (h : Cursor) (i : ℕ) :=
  Spindle.footprint (Spindle.Needle.after i (Spindle.Needle.start (Spindle.initial u h))).data

def volume (h : Cursor) := h.saved.length+h.src.length

theorem sample_le (u : List Bool) (h : Cursor) (i : ℕ) :
    sample u h i ≤ volume h+5*u.length := by
  have a := (Spindle.Needle.field (Spindle.initial u h) ⟨rfl,rfl,rfl,rfl⟩ i).2
  unfold sample
  refine a.trans ?_
  simp only [volume,Spindle.initial,Spindle.footprint,Spindle.cells,List.length_nil]
  omega

theorem volume_draw (d : ℕ) (h : Cursor) : volume (draw d h).2 = volume h := by
  have a := congrArg List.length (HeadTape.draw_spec d h).2.2.1
  simpa only [contents,List.length_append,List.length_reverse,volume] using a

theorem volume_field (d : ℕ) (h : Cursor) :
    volume (field (marks d) h).1.head = volume h := by
  have eq : (field (marks d) h).1 = Spindle.read (marks d) h := by
    simp only [field,Spindle.Needle.execute_eq,Spindle.read]
  rw [eq,Spindle.read_eq,field_eq]
  exact volume_draw d h

abbrev Three := ℕ × ℕ × ℕ
abbrev Seven := ℕ × Three × Three

def pinSpace (u : Timers) (h : Cursor) (i : Three) :=
  let a := field u.cell h
  let b := field u.edges a.1.head
  sample u.cell h i.1 + sample u.edges a.1.head i.2.1 + sample u.past b.1.head i.2.2

def instructionSpace (u : Timers) (h : Cursor) (i : Seven) :=
  let a := field [true,true] h
  let l := pin u a.1.head
  sample [true,true] h i.1 + pinSpace u a.1.head i.2.1 +
    pinSpace l.1.clocks l.1.head i.2.2

theorem pin_le (n m j : ℕ) (h : Cursor) (i : Three) :
    pinSpace (timers n m j) h i ≤ 3*volume h+5*pinBits n m j := by
  let a := (field (marks (cellBits n m)) h).1.head
  let b := (field (marks m) a).1.head
  have x := sample_le (marks (cellBits n m)) h i.1
  have y := sample_le (marks m) a i.2.1
  have z := sample_le (marks j) b i.2.2
  change sample (marks (cellBits n m)) h i.1 + sample (marks m) a i.2.1 + sample (marks j) b i.2.2 ≤ _
  have ea : volume a = volume h := volume_field _ _
  have eb : volume b = volume a := volume_field _ _
  simp only [Extent.marks_length] at x y z
  unfold pinBits
  omega

theorem instruction_le (n m j : ℕ) (h : Cursor) (i : Seven) :
    instructionSpace (timers n m j) h i ≤ 7*volume h+5*blockBits n m j := by
  let a := (field [true,true] h).1.head
  have x := sample_le [true,true] h i.1
  have y := pin_le n m j a i.2.1
  have z := pin_le n m j (draw (pinBits n m j) a).2 i.2.2
  have ea : volume a = volume h := volume_field 2 h
  rw [volume_draw] at z
  simp only [List.length_cons,List.length_nil] at x
  change sample [true,true] h i.1 + pinSpace (timers n m j) a i.2.1 +
    pinSpace (pin (timers n m j) a).1.clocks (pin (timers n m j) a).1.head i.2.2 ≤ _
  rw [(pin_spec n m j a).1]
  unfold blockBits
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.sample_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.volume_draw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.volume_field
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.pin_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.instruction_le
