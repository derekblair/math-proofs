import URMRelayPin
import URMSievePlay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open Routing
open Memory.Frame (marks)
variable {n m j : ℕ} {u : Deck} {s : HeadTape.Stage}

/-- Count the elementary actions in the two operand pins and the
bypass. Feed each returned pair of file packs to the next caller. -/
def issueActions (k : List Bool) (v : Files) (w : Raw.Op) :=
  let a := portCopy w.left.base
  let e := portCopy w.left.edges
  let l := portCopy k
  let r := portCopy l.kept
  let x := pin l.made v ⟨a.kept,e.kept,w.left.regs⟩
  let y := pin r.made x.1.files w.right
  let z := bypass y.1.files a.made e.made
  x.2+y.2+z.2

theorem issue_paid (k : List Bool) (v : Files) (w : Raw.Op) :
    v.work+issueActions k v w ≤ (issue k v w).1.files.work := by
  let a := portCopy w.left.base
  let e := portCopy w.left.edges
  let l := portCopy k
  let r := portCopy l.kept
  let z : Wire := ⟨a.kept,e.kept,w.left.regs⟩
  let x := readPin l.made v z
  let y := readPin r.made x.files w.right
  have one := (pin_eq l.made v z).2
  have two := (pin_eq r.made x.files w.right).2
  have three := (bypass_eq y.files a.made e.made).2
  have same (d : List Bool) (f : Files) (p : Wire) := (pin_eq d f p).1
  simp only [issueActions,same,issue]
  simp only [x,y,z,r,l,a,e] at one two three
  omega

def blockActions (x : Deck) :=
  issueActions x.socket x.files (instruction x.clocks x.program).1.value

def terminalActions (x : Deck) :=
  (pin (portCopy x.socket).made x.files (Storage.pin x.clocks x.program).1.value).2

/-- These inequalities also hold for short inputs and stale
initial packs. Insertion and release can only increase the meter. -/
theorem step_paid (x : Deck) :
    x.files.work+blockActions x ≤ (Decision.Sieve.stepBoth x).1.files.work := by
  let w := (instruction x.clocks x.program).1.value
  let y := (issue x.socket x.files w).1
  have inc : y.files.work ≤ (Storage.commit y.files y.bits).work := by
    simp only [Storage.commit,store,Files.work]
    omega
  rw [Decision.Sieve.stepBoth_eq]
  exact (issue_paid x.socket x.files w).trans inc

theorem terminal_paid (x : Deck) :
    x.files.work+terminalActions x ≤ (terminal x).result.files.work := by
  let k := (portCopy x.socket).made
  let w := (Storage.pin x.clocks x.program).1.value
  let y := readPin k x.files w
  have inc : y.files.work ≤ (closeFiles y.files y.bits).files.work := by
    simp only [closeFiles,Files.work]
    omega
  exact (pin_eq k x.files w).2.trans inc

theorem block_bound (ok : Fits u n m j s) :
    blockActions u ≤ 32*(3*bankSize n m+2*j*cellBits n m)+9*(3*m+2*j)+15 := by
  let w := (fetch (blockLayout n m j) u.program.src).value
  have paid := issue_paid (marks (2+(n+1))) u.files (Raw.encode w)
  have fee := (issue_spec ok.files w).2.2.2.1
  simp only [blockActions,ok.time,ok.socket,(instruction_spec n m j u.program).1]
  exact Nat.le_of_add_le_add_left (paid.trans fee)

theorem terminal_bound (ok : Fits u n m j s) :
    terminalActions u ≤ 32*(bankSize n m+j*cellBits n m)+9*(m+j)+6 := by
  let w := (fetch (pinLayout n m j) u.program.src).value
  have paid := (pin_eq (marks (2+(n+1))) u.files (wire w)).2
  have fee := (readPin_spec ok.files w).2.2.1
  simp only [terminalActions,ok.time,ok.socket,(pin_spec n m j u.program).1,
    portCopy_eq,duplicate_eq]
  exact Nat.le_of_add_le_add_left (paid.trans fee)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.issue_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.step_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.terminal_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.block_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.terminal_bound
