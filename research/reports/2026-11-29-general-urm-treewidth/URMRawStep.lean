import URMRawParse

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

structure State where
  program : Cursor
  bank : List Bool
  file : List Bool
  clocks : Control
  reads : ℕ
  writes : ℕ
  count : ℕ

/-- All three numbers are audit counters. The operator sees
only the cursor, data and remaining unary tapes. -/
def tick (s : State) : State :=
  let x := readCode s.clocks.row s.program
  let z := dispatchBits ⟨s.clocks.socket,x.clocks.cell⟩ s.bank s.file x.value
  let t := pushBits z.stack z.bits
  let c : Timers := ⟨z.clocks.cell,x.clocks.edges,true::x.clocks.past⟩
  ⟨x.head,z.bank,t.1,⟨c,z.clocks.socket⟩,s.reads+x.reads+z.reads,
    s.writes+t.2,s.count+1⟩

def snapshot (n m j : ℕ) (s : HeadTape.Stage) : State :=
  ⟨⟨s.saved,s.pass.rest⟩,s.bank,s.pass.stack,control n m j,
    s.pass.reads,s.pass.writes,j⟩

theorem tick_eq (n m j : ℕ) (s : HeadTape.Stage) :
    tick (snapshot n m j s) = snapshot n m (j+1) (HeadTape.cycle n m j s) := by
  have w : Widths.mk (marks (2+(n+1))) (timers n m j).cell = widths n m := rfl
  simp only [tick,snapshot,control,readCode_port,w,dispatch_eq,push_eq,HeadTape.cycle_eq,
    advance,HeadTape.read_size]
  <;> simp only [timers,widths,marks_succ j]

def loop : List Bool → State → State
  | [], s => s
  | _::rest, s => loop rest (tick s)

theorem loop_eq (n m r j : ℕ) (s : HeadTape.Stage) :
    loop (marks r) (snapshot n m j s) =
      snapshot n m (j+r) (HeadTape.process n m r j s) := by
  induction r generalizing j s with
  | zero => rfl
  | succ r ih =>
    rw [marks_succ r,loop,tick_eq,ih,HeadTape.process,
      show j+1+r = j+r.succ by omega]

def executeBits (u : Kit) (t b : List Bool) :=
  loop u.steps ⟨⟨[],t⟩,b,[],⟨⟨u.cell,u.edges,[]⟩,u.socket⟩,0,0,0⟩

theorem executeBits_eq (n m r : ℕ) (t b : List Bool) :
    executeBits (kit n m r) t b = snapshot n m r (HeadTape.execute n m r t b) := by
  have h := loop_eq n m r 0 ⟨⟨[],t,0,0,0⟩,b,[],0⟩
  rw [zero_add] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.tick_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.loop_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.executeBits_eq
