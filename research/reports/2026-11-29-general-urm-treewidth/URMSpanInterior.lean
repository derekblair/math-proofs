import URMSpanReader
import URMSpanPicks

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span
open Routing
variable {n m j r : ℕ} {t b : List Bool}

/-- Extra room for a full instruction, reused at the final pin.
This counts each cursor and each selected file again at every
pass. The more economical boundary estimate remains separate. -/
def extra (n m r : ℕ) :=
  7*tapeBits n m r+5*blockBits n m r+
    (3*bank n m (bankSize n m)+2*regs n m r (r*cellBits n m))

def Interior (u : Deck) (base peak : ℕ) : Prop :=
  (∀ i p, FiveSeen u.socket u.files (instruction u.clocks u.program).1.value p →
    base+instructionSpace u.clocks u.program i+p ≤ peak) ∧
  (∀ i p, PairSeen u.files (pin u.clocks u.program).1.value p →
    base+pinSpace u.clocks u.program i+p ≤ peak)

theorem reads {u : Deck} {s : HeadTape.Stage} (ok : Fits u n m j s)
    (h : Limits n m (bankSize n m) (j*cellBits n m) u.files)
    (size : volume u.program = tapeBits n m r) (jr : j ≤ r)
    {a z : ℕ} (le : a ≤ z) : Interior u a (z+extra n m r) := by
  have d := Nat.mul_le_mul_right (cellBits n m) jr
  have op := (instruction_spec n m j u.program).1
  have term := (pin_spec n m j u.program).1
  unfold Interior
  rw [ok.time,ok.socket,op,term]
  constructor
  · intro i p seen
    have x := instruction_le n m j u.program i
    have y := five_le ok.files h (fetch (blockLayout n m j) u.program.src).value seen
    simp only [extra,blockBits,pinBits,regs,size] at x y ⊢
    omega
  · intro i p seen
    have x := pin_le n m j u.program i
    have y := pair_le ok.files h (fetch (pinLayout n m j) u.program.src).value seen
    simp only [extra,blockBits,pinBits,regs,size] at x y ⊢
    omega

/-- No trace of selector inputs or assumed pack bound is needed.
Use precisely the files and program cursor after the first j
blocks. Either the block or terminal reader fits there. -/
theorem interior (tc : t.length = tapeBits n m r) (bc : b.length = bankSize n m)
    (jr : j ≤ r) {a z : ℕ} (le : a ≤ z) :
    Interior (prefixDeck n m j t b) a (z+extra n m r) := by
  have ok := prefixDeck_fits n m j t b
  have h := prefix_limits n m j t b
  rw [bc] at h
  have size := congrArg List.length (HeadTape.execute_space n m j t b).1
  refine reads ok h ?_ jr le
  rw [ok.code]
  simpa only [HeadTape.contents,List.length_append,List.length_reverse,tc,volume] using size

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.reads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.interior
