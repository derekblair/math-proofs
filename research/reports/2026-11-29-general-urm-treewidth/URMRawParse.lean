import URMRawFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def readCode (u : Timers) (h : Cursor) : Parsed Op :=
  let a := Spindle.read [true,true] h
  let l := readWire u a.head
  let r := readWire l.clocks l.head
  ⟨⟨a.bits.headD false,a.bits.tail.headD false,l.value,r.value⟩,
    r.head,r.clocks,a.reads+(l.reads+r.reads)⟩

def eraseOp (x : Instruction n m) : Op :=
  ⟨x.skip,x.alt,eraseLead x.left,eraseLead x.right⟩

theorem readCode_eq (n m j : ℕ) (h : Cursor) :
    readCode (timers n m j) h =
      mapParsed eraseOp (readOp n m (timers n m j) h) := by
  have a := congrArg Prod.fst (flags_eq (draw 2 h).1)
  have b := congrArg Prod.snd (flags_eq (draw 2 h).1)
  dsimp only at a b
  have two : [true,true] = marks 2 := rfl
  simp only [readCode,two,Spindle.read_eq,readOp,field_eq,a,b,readWire_eq,mapParsed,
    lead_eq,eraseOp]

theorem readCode_port (n m j : ℕ) (h : Cursor) :
    readCode (timers n m j) h =
      ⟨encode (fetch (blockLayout n m j) h.src).value,
        ⟨(HeadTape.port (blockLayout n m j) h.saved h.src).2,
          (fetch (blockLayout n m j) h.src).rest⟩,timers n m j,blockBits n m j⟩ := by
  rw [readCode_eq,op_port] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.readCode_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.readCode_port
