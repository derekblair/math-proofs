import URMSequentialEval

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing
structure Measured (α : Type) where
  out : Output α
  reads : ℕ
  writes : ℕ

abbrev Test (m : ℕ) := Bus m → Bus m → Measured (Bus (m+1))

/-- Read the original bank and write a fresh conditioned bank on each
query. The scalar filter takes its input directly from the output wires.
The evaluator still writes the cell to the answer string. -/
def query (n m r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1)) :
    Test m := fun q d =>
  let x := fetch (bankLayout n m) b
  let a := condition x.value q d
  let h := emit [] (frames (socketLayout n) a.value)
  let y := evaluate n m r t h.1
  let c := scalar w k y.out.value
  ⟨⟨c.value,a.gates+y.out.gates+c.gates⟩,x.reads+y.reads,h.2+y.writes⟩

def queryReads (n m r : ℕ) := bankSize n m + readCost n m r
def queryWrites (n m r : ℕ) := bankSize n m + writeCost n m r

variable {n m : ℕ}

theorem fetch_bank (b : Bank n m) :
    fetch (bankLayout n m) (frames (socketLayout n) b) = ⟨b,[],bankSize n m⟩ := by
  have h := fetch_record (bankLayout n m) b []
  rw [List.append_nil] at h
  exact h.trans (congrArg (fun u => Readout.mk b [] u) (spanBits_eq _ _))

theorem query_spec (r : ℕ) (t : Bus (tapeBits n m r)) (b : Bank n m)
    (w : Bus (n+1)) (k : Bus (m+1)) (q d : Bus m) :
    query n m r (List.ofFn t) (frames (socketLayout n) b) w k q d =
      ⟨probe n m r t ((bankLayout n m).write b) w k q d,queryReads n m r,queryWrites n m r⟩ := by
  simp only [query,fetch_bank,emit_spec,List.append_nil,frames_length,evaluate_exact,
    target,probe,Layout.recover,queryReads,queryWrites,bankSize]

/-- A measured test agrees with a fixed wired probe at every pair
of masks, with uniform prices for reads and writes. -/
def Prices (p : Test m) (f : Probe m) (a b : ℕ) :=
  ∀ q d, p q d = ⟨f q d,a,b⟩

theorem query_prices (r : ℕ) (t : Bus (tapeBits n m r)) (b : Bank n m)
    (w : Bus (n+1)) (k : Bus (m+1)) :
    Prices (query n m r (List.ofFn t) (frames (socketLayout n) b) w k)
      (probe n m r t ((bankLayout n m).write b) w k) (queryReads n m r) (queryWrites n m r) :=
  query_spec r t b w k

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.fetch_bank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.query_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.query_prices
