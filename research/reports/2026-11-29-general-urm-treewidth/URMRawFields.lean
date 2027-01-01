import URMRawIssue

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def readWire (u : Timers) (h : Cursor) : Parsed Wire :=
  let a := Spindle.read u.cell h
  let b := Spindle.read u.edges a.head
  let c := Spindle.read u.past b.head
  ⟨⟨a.bits,b.bits,c.bits⟩,c.head,⟨a.timer,b.timer,c.timer⟩,a.reads+(b.reads+c.reads)⟩

def eraseLead (x : Lead n m) : Wire :=
  ⟨record (cellLayout n m) x.base,x.edges,x.regs⟩

def mapParsed {α β : Type} (f : α → β) (x : Parsed α) : Parsed β :=
  ⟨f x.value,x.head,x.clocks,x.reads⟩

theorem eraseCell (x : Bus (cellBits n m)) :
    record (cellLayout n m) (fetch (cellLayout n m) (List.ofFn x)).value = List.ofFn x := by
  rw [decode,record,cell_lossless n m x]

theorem readWire_eq (n m j : ℕ) (h : Cursor) :
    readWire (timers n m j) h =
      mapParsed eraseLead (readLead n m (timers n m j) h) := by
  simp only [readWire,Spindle.read_eq,timers,readLead,field_eq,mapParsed,eraseLead,eraseCell]

theorem readWire_port (n m j : ℕ) (h : Cursor) :
    readWire (timers n m j) h =
      ⟨wire (fetch (pinLayout n m j) h.src).value,(draw (pinBits n m j) h).2,
        timers n m j,pinBits n m j⟩ := by
  rw [readWire_eq,final_port] <;> rfl

theorem flags_eq (x : Bus 2) :
    let z := (fetch (flagBit.pair flagBit) (List.ofFn x)).value
    ((List.ofFn x).headD false,(List.ofFn x).tail.headD false) = z := by
  let p := flagBit.pair flagBit
  have eq : List.ofFn x = [(p.parse x).1,(p.parse x).2] := by
    rw [← flags_word (p.parse x)]
    exact congrArg List.ofFn (pair_lossless flag_lossless flag_lossless x).symm
  rw [decode,eq] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.eraseCell
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.readWire_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.readWire_port
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.flags_eq
