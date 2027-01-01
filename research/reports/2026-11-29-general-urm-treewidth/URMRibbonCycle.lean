import URMRibbonOutput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks marks_succ)

structure Control where
  row : Timers
  socket : List Bool

def control (n m j : ℕ) : Control := ⟨timers n m j,marks (2+(n+1))⟩

structure Machine where
  stage : HeadTape.Stage
  ctrl : Control
  count : ℕ

/-- The program reader and register sweeps use the same cell
timer in turn. Push a past mark only after both operands and
the bypass have finished using the old file. -/
def advanceOne (n m : ℕ) (a : Machine) : Machine :=
  let u := a.stage
  let w := readOp n m a.ctrl.row ⟨u.saved,u.pass.rest⟩
  let y := perform ⟨a.ctrl.socket,w.clocks.cell⟩ u.bank u.pass.stack w.value
  let t := pushBits y.1.stack (record (cellLayout n m) y.1.scan.out.value)
  let c : Timers := ⟨y.2.cell,w.clocks.edges,true::w.clocks.past⟩
  ⟨⟨⟨t.1,w.head.src,u.pass.gates+y.1.scan.out.gates,
     u.pass.reads+w.reads+y.1.scan.reads,u.pass.writes+t.2⟩,
     y.1.bank,w.head.saved,u.extra+7*w.reads+y.1.extra+t.2⟩,⟨c,y.2.socket⟩,a.count+1⟩

theorem advance_eq (n m j : ℕ) (u : HeadTape.Stage) (i : ℕ) :
    advanceOne n m ⟨u,control n m j,i⟩ =
      ⟨Serial.cycle n m j u,control n m (j+1),i+1⟩ := by
  have w : Widths.mk (marks (2+(n+1))) (timers n m j).cell = widths n m := rfl
  simp only [advanceOne,control,op_port,w,perform_eq,push_eq]
  simp only [Serial.cycle,HeadTape.port_eq,HeadTape.read_size,timers,widths,marks_succ j]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.advance_eq
