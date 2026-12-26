import URMSequentialProgram

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing
structure Result (n m : ℕ) where
  out : Output (Cell n m)
  bits : List Bool
  rest : List Bool
  reads : ℕ
  writes : ℕ

/-- One last pin, even for an empty program. Materialize the answer
in its own bit string, including the data of a disabled result. -/
def evaluate (n m r : ℕ) (t b : List Bool) : Result n m :=
  let u := executeList n m b t r
  let w := fetch (pinLayout n m r) u.rest
  let z := plug b u.stack w.value
  let a := emit [] (record (cellLayout n m) z.out.value)
  ⟨⟨z.out.value,u.gates+z.out.gates⟩,a.1,w.rest,u.reads+w.reads+z.reads,u.writes+a.2⟩

def readCost (n m r : ℕ) :=
  tapeBits n m r + (3*r+1)*bankSize n m + r*r*cellBits n m

def writeCost (n m r : ℕ) := (r+1)*cellBits n m

theorem reads_eq (n m r : ℕ) :
    prefixReads n m r + pinBits n m r + (bankSize n m + r*cellBits n m) =
      readCost n m r := by
  have h : prefixReads n m r + r*cellBits n m =
      codeBits n m r + 3*r*bankSize n m + r*r*cellBits n m := by
    induction r with
    | zero => simp [prefixReads,codeBits]
    | succ j ih =>
      rw [prefixReads,codeBits]
      calc
        _ = (prefixReads n m j + j*cellBits n m) + blockBits n m j +
            3*bankSize n m + (2*j+1)*cellBits n m := by ring
        _ = _ := by rw [ih]; ring
  calc
    _ = (prefixReads n m r + r*cellBits n m) + pinBits n m r + bankSize n m := by ring
    _ = _ := by rw [h,readCost,tapeBits]; ring

variable {n m : ℕ}

def target (x : Output (Cell n m)) (r : ℕ) (s : List Bool) : Result n m :=
  ⟨x,record (cellLayout n m) x.value,s,readCost n m r,writeCost n m r⟩

/-- Arbitrary program contents, including noncanonical control bits.
The bank is encoded socket by socket. This identifies the entire gate
result, the written bits, the suffix and both access counters. -/
theorem evaluate_spec (r : ℕ) (t : Bus (tapeBits n m r)) (b : Bank n m) (s : List Bool) :
    evaluate n m r (List.ofFn t ++ s) (frames (socketLayout n) b) =
      target (evalBits n m r t ((bankLayout n m).write b)) r s := by
  rw [evaluate,split_bits (codeBits n m r) (pinBits n m r) t s]
  simp only [executeList_spec,expected,fetch_bits,plug_spec,emit_spec,List.append_nil,
    record_length,target,evalBits,Layout.recover,reads_eq,writeCost,Nat.succ_mul]

theorem evaluate_exact (r : ℕ) (t : Bus (tapeBits n m r)) (b : Bank n m) :
    evaluate n m r (List.ofFn t) (frames (socketLayout n) b) =
      target (evalBits n m r t ((bankLayout n m).write b)) r [] := by
  simpa only [List.append_nil] using evaluate_spec r t b []

theorem evaluate_cost (r : ℕ) (t : Bus (tapeBits n m r)) (b : Bank n m) :
    let y := evaluate n m r (List.ofFn t) (frames (socketLayout n) b)
    y.out.gates = price n m r ∧ y.reads = readCost n m r ∧
    y.writes = writeCost n m r ∧ y.rest = [] ∧ y.bits.length = cellBits n m := by
  intro y
  unfold y
  rw [evaluate_exact]
  exact ⟨evalBits_gates _ _ _ _ _,rfl,rfl,rfl,record_length _ _⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.reads_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.evaluate_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.evaluate_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.evaluate_cost
