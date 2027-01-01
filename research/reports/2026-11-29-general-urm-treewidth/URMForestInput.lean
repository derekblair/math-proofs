import URMStreamTree
import URMStreamLink
import URMAllocationBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open URMTreewidth Linker Linker.Producer Sequential

/-- Keep the producer's original counters inside. The outer counters
include stack and table traffic, stream traffic and the control
tests for finding, comparing and inserting rows and generating codes.
Run the composed script writer once. Charge both its writes and
the linker's reads inside, and the linker's framing tests outside. -/
def finishSlotted (t B N q m k : ℕ) (c : Readout (Outline (t+1) k))
    (a : Tally (Stream.Node (t+1))) : Tally (Readout (Prepared m)) :=
  let n := Nat.log 2 m + 1 + B
  let d := readDense (k+1) q n c.rest
  let g := d.value.value.length - m
  let w := a.value.script []
  let z := Stream.link t N g m (pairs c.value) d.value.value w.1
  let result : Prepared m :=
    ⟨z.out.value,g,a.value.gates+d.value.gates,w.2+z.out.reads,a.value.visits⟩
  ⟨⟨result,d.rest,c.reads+d.reads⟩,a.gates,a.traffic,a.control+z.tests⟩

def slotted (t B N q m k : ℕ) (xs : List Bool) : Tally (Readout (Prepared m)) :=
  let c := readOutline t k N xs
  finishSlotted t B N q m k c (Stream.produce (Nat.log 2 m + 1 + B) m c.value)

theorem slotted_eq (t B N q m k : ℕ) (xs : List Bool) :
    (slotted t B N q m k xs).value = Producer.readAt t B N q m k xs := by
  simp only [slotted,finishSlotted,Stream.link_eq,Stream.produce_eq,Stream.reference,Stream.literal,
    build_eq,storedResult,Producer.readAt]

/-- Only the control allowance increases. Each framing decision
uses a bit already charged to the linker, including on short input. -/
def InputBudget {m : ℕ} (b slots : ℕ) (p : Prepared m) (gates traffic control : ℕ) :=
  gates ≤ p.visits * visitLimit b ∧
  traffic ≤ p.visits * CodeGen.trafficLimit b + slots * TableTape.transfers b ∧
  control ≤ p.visits * 7 + slots * TableTape.insertTests b + p.transfers

theorem slotted_bound (t B N q m k : ℕ) (xs : List Bool) :
    let z := slotted t B N q m k xs
    let tree := openTree (readOutline t k N xs).value
    InputBudget (t+1) (total (fun _ => 1) tree * TableTape.layerLimit (t+1))
      z.value.value z.gates z.traffic z.control := by
  let n := Nat.log 2 m + 1 + B
  let c := readOutline t k N xs
  let d := readDense (k+1) q n c.rest
  let a := Stream.produce n m c.value
  let w := a.value.script []
  let z := Stream.link t N (d.value.value.length - m) m (pairs c.value) d.value.value w.1
  obtain ⟨gates,traffic,control⟩ := Stream.produce_bound n m c.value
  have tests : z.tests ≤ w.2 + z.out.reads := z.small.trans (Nat.le_add_left _ _)
  exact ⟨gates,traffic,Nat.add_le_add control tests⟩

def slotInput (t N q : ℕ) (xs : List Bool) : List Bool × ℕ :=
  let d := Nat.log 2 q + 1
  let c := Allocation.readTree d N xs
  let y := Allocation.translate c.value (Allocation.blank (t+1) d)
  let z := emit c.rest y.bits
  (z.1,c.reads+y.gates+y.probes+z.2)

def read (t B N q m : ℕ) (xs : List Bool) : Tally (Allocation.Run m) :=
  let z := slotInput t N q xs
  let a := slotted t B N q m (Nat.log 2 q) z.1
  ⟨⟨a.value,z.2⟩,a.gates,a.traffic,a.control⟩

theorem read_eq (t B N q m : ℕ) (xs : List Bool) :
    (read t B N q m xs).value = Allocation.run t B N q m xs := by
  simp only [read,slotInput,slotted_eq,Allocation.run,Allocation.runAt,readProgram]

/-- The allowance on a general input uses the tree actually decoded.
No estimate on its size from an untrusted height parameter is needed. -/
def decoded (t N d : ℕ) (xs : List Bool) :=
  let c := Allocation.readTree (d+1) N xs
  let y := Allocation.translate c.value (Allocation.blank (t+1) (d+1))
  openTree (readOutline t d N (emit c.rest y.bits).1).value

theorem read_bound (t B N q m : ℕ) (xs : List Bool) :
    let z := read t B N q m xs
    let tree := decoded t N (Nat.log 2 q) xs
    InputBudget (t+1) (total (fun _ => 1) tree * TableTape.layerLimit (t+1))
      z.value.result.value z.gates z.traffic z.control := by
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

variable {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem decoded_nodes (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    total (fun _ => 1) (decoded t td.nodeCount (Nat.log 2 (Fintype.card V))
      (Allocation.namedInput B td a Q D)) = td.nodeCount := by
  change total (fun _ => 1) (decoded t td.nodeCount (Dense.vertexLog V)
    (Allocation.namedInput B td a Q D)) = td.nodeCount
  simp only [decoded,Allocation.namedInput,Allocation.read_named,
    Allocation.translate_root valid,emit_spec,read_root]
  rw [root,tree_eq]
  exact schedule_nodes (unrestricted V) td (fun _ => (0 : Fin (t+1)))

theorem prepare_bounds (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    let z := Forest.prepare t B td a Q D
    InputBudget (t+1) (td.nodeCount * TableTape.layerLimit (t+1))
      z.value.result.value z.gates z.traffic z.control := by
  simpa only [Forest.prepare,decoded_nodes valid B a Q D] using
    read_bound t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.slotted_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.slotted_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.read_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.read_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.prepare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.decoded_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.prepare_bounds
