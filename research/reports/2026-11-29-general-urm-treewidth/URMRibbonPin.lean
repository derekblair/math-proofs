import URMRibbonSplit

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks)

/-- No layout index for the register file. Its selectors arrive
in stack order, with the newest register first. -/
structure Lead (n m : ℕ) where
  base : Cell n m
  edges : List Bool
  regs : List Bool

def flatten {n m j : ℕ} (x : PinWord n m j) : Lead n m :=
  ⟨x.base,List.ofFn x.edges,List.ofFn x.regs⟩

structure Timers where
  cell : List Bool
  edges : List Bool
  past : List Bool

def timers (n m j : ℕ) : Timers := ⟨marks (cellBits n m),marks m,marks j⟩

structure Parsed (α : Type) where
  value : α
  head : Cursor
  clocks : Timers
  reads : ℕ

def readLead (n m : ℕ) (u : Timers) (h : Cursor) : Parsed (Lead n m) :=
  let a := takeField u.cell h
  let b := takeField u.edges a.head
  let c := takeField u.past b.head
  ⟨⟨(fetch (cellLayout n m) a.bits).value,b.bits,c.bits⟩,c.head,
    ⟨a.timer,b.timer,c.timer⟩,a.reads+(b.reads+c.reads)⟩

theorem lead_eq (n m j : ℕ) (h : Cursor) :
    readLead n m (timers n m j) h =
      ⟨flatten ((pinLayout n m j).parse (draw (pinBits n m j) h).1),
        (draw (pinBits n m j) h).2,timers n m j,pinBits n m j⟩ := by
  have bits := split_draw (cellBits n m) (m+j) h
  rw [split_draw m j (draw (cellBits n m) h).2] at bits
  simp only [readLead,timers,field_eq,decode,pinBits,bits,join_draw m j,
    join_draw (cellBits n m) (m+j)]
  simp only [flatten,pinLayout,Layout.via,Layout.pair,front_concat,back_concat,raw,id]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.lead_eq
