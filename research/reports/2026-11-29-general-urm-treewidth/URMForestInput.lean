import URMForestProducer
import URMAllocationBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open URMTreewidth Linker Linker.Producer Sequential

/-- Keep the producer's original counters inside. The outer counters
record gates, both directions of stream traffic and code loop control. -/
def slotted (t B N q m k : ℕ) (xs : List Bool) : Tally (Readout (Prepared m)) :=
  let n := Nat.log 2 m + 1 + B
  let c := readOutline t k N xs
  let d := readDense (k+1) q n c.rest
  let g := d.value.value.length - m
  let a := build n m c.value
  let w := emit [] (Template.tape a.value.data)
  let z := Template.consume t N g m (pairs c.value) d.value.value w.1
  let result : Prepared m :=
    ⟨z.value,g,a.value.gates+d.value.gates,w.2+z.reads,a.value.visits⟩
  ⟨⟨result,d.rest,c.reads+d.reads⟩,a.gates,a.traffic,a.control⟩

theorem slotted_eq (t B N q m k : ℕ) (xs : List Bool) :
    (slotted t B N q m k xs).value = Producer.readAt t B N q m k xs := by
  simp only [slotted,build_eq,Producer.readAt]

theorem slotted_bound (t B N q m k : ℕ) (xs : List Bool) :
    let z := slotted t B N q m k xs
    z.gates ≤ z.value.value.visits * visitLimit (t+1) ∧
      z.traffic ≤ z.value.value.visits * CodeGen.trafficLimit (t+1) ∧
      z.control ≤ z.value.value.visits * 7 :=
  build_bound (Nat.log 2 m + 1 + B) m (readOutline t k N xs).value

def read (t B N q m : ℕ) (xs : List Bool) : Tally (Allocation.Run m) :=
  let d := Nat.log 2 q + 1
  let c := Allocation.readTree d N xs
  let y := Allocation.translate c.value (Allocation.blank (t+1) d)
  let z := emit c.rest y.bits
  let a := slotted t B N q m (Nat.log 2 q) z.1
  ⟨⟨a.value,c.reads+y.gates+y.probes+z.2⟩,a.gates,a.traffic,a.control⟩

theorem read_eq (t B N q m : ℕ) (xs : List Bool) :
    (read t B N q m xs).value = Allocation.run t B N q m xs := by
  simp only [read,slotted_eq,Allocation.run,Allocation.runAt,readProgram]

theorem read_bound (t B N q m : ℕ) (xs : List Bool) :
    let z := read t B N q m xs
    z.gates ≤ z.value.result.value.visits * visitLimit (t+1) ∧
      z.traffic ≤ z.value.result.value.visits * CodeGen.trafficLimit (t+1) ∧
      z.control ≤ z.value.result.value.visits * 7 := by
  let d := Nat.log 2 q + 1
  let c := Allocation.readTree d N xs
  let y := Allocation.translate c.value (Allocation.blank (t+1) d)
  exact slotted_bound t B N q m (Nat.log 2 q) (emit c.rest y.bits).1

variable {V : Type} [LinearOrder V] [Fintype V]

def prepare (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  read t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem prepare_eq (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    (prepare t B td a Q D).value = Allocation.prepare t B td a Q D :=
  read_eq t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem prepare_bounds (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let z := Forest.prepare t B td a Q D
    z.gates ≤ z.value.result.value.visits * visitLimit (t+1) ∧
      z.traffic ≤ z.value.result.value.visits * CodeGen.trafficLimit (t+1) ∧
      z.control ≤ z.value.result.value.visits * 7 :=
  read_bound t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.slotted_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.slotted_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.read_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.read_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.prepare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.prepare_bounds
