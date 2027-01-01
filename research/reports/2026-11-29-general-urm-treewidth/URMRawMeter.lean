import URMRawSweeps
import URMRawPlay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

def readFee (u : List Bool) (h : Cursor) :=
  (Spindle.run (Spindle.initial u h)).2

theorem readFee_le (d : ℕ) (h : Cursor) : readFee (marks d) h ≤ 17*d+2 := by
  simpa only [Extent.marks_length] using Spindle.cost_le (marks d) h

/-- Direct sum over the calls in readWire, including empty
selector lists. The next field starts at the returned cursor. -/
def wireWork (u : Timers) (h : Cursor) :=
  let x := Spindle.read u.cell h
  let y := Spindle.read u.edges x.head
  readFee u.cell h+readFee u.edges x.head+readFee u.past y.head

theorem wireWork_le (n m j : ℕ) (h : Cursor) :
    wireWork (timers n m j) h ≤ 17*pinBits n m j+6 := by
  let x := Spindle.read (marks (cellBits n m)) h
  let y := Spindle.read (marks m) x.head
  have a := readFee_le (cellBits n m) h
  have b := readFee_le m x.head
  have c := readFee_le j y.head
  change readFee (marks (cellBits n m)) h+readFee (marks m) x.head+
    readFee (marks j) y.head ≤ _
  unfold pinBits
  omega

def codeWork (u : Timers) (h : Cursor) :=
  let a := Spindle.read [true,true] h
  let x := readWire u a.head
  readFee [true,true] h+wireWork u a.head+wireWork x.clocks x.head

theorem codeWork_le (n m j : ℕ) (h : Cursor) :
    codeWork (timers n m j) h ≤ 17*blockBits n m j+14 := by
  let a := Spindle.read [true,true] h
  let x := readWire (timers n m j) a.head
  have c : x.clocks = timers n m j := by simp only [x,readWire_port]
  have f : readFee [true,true] h ≤ 17*2+2 := readFee_le 2 h
  have l := wireWork_le n m j a.head
  have r := wireWork_le n m j x.head
  change readFee [true,true] h+wireWork (timers n m j) a.head+
    wireWork x.clocks x.head ≤ _
  rw [c,blockBits]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.readFee_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.wireWork_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.codeWork_le
