import URMHeadPort
import URMHeadBlock

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing

structure Stage where
  pass : Pass
  bank : List Bool
  saved : List Bool
  extra : ℕ

/-- Seven additional operations per program bit include its
eventual return. Every register push adds a head movement. -/
def cycle (n m j : ℕ) (u : Stage) : Stage :=
  let w := port (blockLayout n m j) u.saved u.pass.rest
  let y := issue u.bank u.pass.stack w.1.value
  let t := emit y.stack (record (cellLayout n m) y.scan.out.value)
  ⟨⟨t.1,w.1.rest,u.pass.gates+y.scan.out.gates,
    u.pass.reads+w.1.reads+y.scan.reads,u.pass.writes+t.2⟩,y.bank,w.2,
    u.extra+7*w.1.reads+y.extra+t.2⟩

def stepFee (n m j : ℕ) := 7*blockBits n m j + blockFee n m j + cellBits n m

theorem cycle_eq (n m j : ℕ) (u : Stage) :
    cycle n m j u =
      ⟨advance n m j u.bank u.pass,u.bank,(port (blockLayout n m j) u.saved u.pass.rest).2,
        u.extra+stepFee n m j⟩ := by
  simp only [cycle,port_eq,issue_eq,advance,emit_spec,record_length,read_size,stepFee,add_assoc]

/-- Iterate forward. Only the layout index and the number of
remaining blocks control the sequence of block widths. -/
def process (n m : ℕ) : ℕ → ℕ → Stage → Stage
  | 0, _, u => u
  | r+1, j, u => process n m r (j+1) (cycle n m j u)

theorem process_succ (n m r j : ℕ) (u : Stage) :
    process n m (r+1) j u = cycle n m (j+r) (process n m r j u) := by
  induction r generalizing j u with
  | zero => rfl
  | succ r ih =>
    rw [process,ih,show j+1+r = j+(r+1) by omega] <;> rfl

def execute (n m r : ℕ) (t b : List Bool) :=
  process n m r 0 ⟨⟨[],t,0,0,0⟩,b,[],0⟩

theorem execute_succ (n m r : ℕ) (t b : List Bool) :
    execute n m (r+1) t b = cycle n m r (execute n m r t b) := by
  unfold execute
  rw [process_succ,zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.cycle_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.process_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.execute_succ
