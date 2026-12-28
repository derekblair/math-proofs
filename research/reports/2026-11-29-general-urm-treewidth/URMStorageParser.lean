import URMStorageIssue
import URMNeedleSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Return the word and charge of the same six-head run. -/
def field (xs : List Bool) (h : Cursor) : Slice × ℕ :=
  let z := Spindle.Needle.execute (Spindle.initial xs h)
  (Spindle.observe z.1,z.2)

def pin (u : Timers) (h : Cursor) : Parsed Wire × ℕ :=
  let a := field u.cell h
  let b := field u.edges a.1.head
  let c := field u.past b.1.head
  (⟨⟨a.1.bits,b.1.bits,c.1.bits⟩,c.1.head,⟨a.1.timer,b.1.timer,c.1.timer⟩,
    a.1.reads+(b.1.reads+c.1.reads)⟩,a.2+b.2+c.2)

def instruction (u : Timers) (h : Cursor) : Parsed Op × ℕ :=
  let a := field [true,true] h
  let l := pin u a.1.head
  let r := pin l.1.clocks l.1.head
  (⟨⟨a.1.bits.headD false,a.1.bits.tail.headD false,l.1.value,r.1.value⟩,
    r.1.head,r.1.clocks,a.1.reads+(l.1.reads+r.1.reads)⟩,a.2+l.2+r.2)

theorem pin_eq (u : Timers) (h : Cursor) : pin u h = (readWire u h,wireWork u h) := by
  simp only [pin,field,Spindle.Needle.execute_eq] <;> rfl

theorem instruction_eq (u : Timers) (h : Cursor) :
    instruction u h = (readCode u h,codeWork u h) := by
  simp only [instruction,pin_eq,field,Spindle.Needle.execute_eq] <;> rfl

theorem pin_spec (n m j : ℕ) (h : Cursor) :
    let x := pin (timers n m j) h
    x.1 = ⟨wire (fetch (pinLayout n m j) h.src).value,(draw (pinBits n m j) h).2,
      timers n m j,pinBits n m j⟩ ∧ x.2 ≤ 17*pinBits n m j+6 := by
  rw [pin_eq]
  exact ⟨readWire_port n m j h,wireWork_le n m j h⟩

theorem instruction_spec (n m j : ℕ) (h : Cursor) :
    let x := instruction (timers n m j) h
    x.1 = ⟨encode (fetch (blockLayout n m j) h.src).value,
      ⟨(HeadTape.port (blockLayout n m j) h.saved h.src).2,
        (fetch (blockLayout n m j) h.src).rest⟩,timers n m j,blockBits n m j⟩ ∧
      x.2 ≤ 17*blockBits n m j+14 := by
  rw [instruction_eq]
  exact ⟨readCode_port n m j h,codeWork_le n m j h⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.pin_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.instruction_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.pin_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.instruction_spec
