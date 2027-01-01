import URMRibbonPin

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks)

structure Instruction (n m : ℕ) where
  skip : Bool
  alt : Bool
  left : Lead n m
  right : Lead n m

def unpack {n m j : ℕ} (w : Block n m j) : Instruction n m :=
  ⟨w.skip,w.alt,flatten w.left,flatten w.right⟩

def readOp (n m : ℕ) (u : Timers) (h : Cursor) : Parsed (Instruction n m) :=
  let a := takeField (marks 2) h
  let flags := (fetch (flagBit.pair flagBit) a.bits).value
  let l := readLead n m u a.head
  let r := readLead n m l.clocks l.head
  ⟨⟨flags.1,flags.2,l.value,r.value⟩,r.head,r.clocks,a.reads+(l.reads+r.reads)⟩

theorem op_eq (n m j : ℕ) (h : Cursor) :
    readOp n m (timers n m j) h =
      ⟨unpack ((blockLayout n m j).parse (draw (blockBits n m j) h).1),
        (draw (blockBits n m j) h).2,timers n m j,blockBits n m j⟩ := by
  let d := pinBits n m j
  have bits := split_draw 2 (d+d) h
  rw [split_draw d d (draw 2 h).2] at bits
  dsimp only [d] at bits
  simp only [readOp,field_eq,decode,lead_eq,blockBits,bits,
    join_draw (pinBits n m j) (pinBits n m j),
    join_draw 2 (pinBits n m j + pinBits n m j)]
  simp only [unpack,blockLayout,Layout.via,Layout.pair,front_concat,back_concat]

theorem op_port (n m j : ℕ) (h : Cursor) :
    readOp n m (timers n m j) h =
      ⟨unpack (fetch (blockLayout n m j) h.src).value,
        ⟨(HeadTape.port (blockLayout n m j) h.saved h.src).2,
          (fetch (blockLayout n m j) h.src).rest⟩,timers n m j,blockBits n m j⟩ := by
  rw [op_eq,port_value,← port_rest (blockLayout n m j) h] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.op_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.op_port
