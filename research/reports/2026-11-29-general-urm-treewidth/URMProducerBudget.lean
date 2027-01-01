import URMProducerSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open Dense URMTreewidth Sequential Template

variable {V : Type} [LinearOrder V] [Fintype V]

def inputLimit (t B : ℕ) (td : NiceTD V) :=
  let n := Nat.log 2 td.introEdges.card + 1 + B
  let q := Fintype.card V
  td.nodeCount * outlineWidth t (vertexLog V) + q*q*((2+(n+1))+2)

theorem input_length (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    (input t B td a Q D).length ≤ inputLimit t B td := by
  simp only [input,root,List.length_append,dense_length,inputLimit]
  exact Nat.add_le_add (outline_length td _) (Nat.mul_le_mul_right _ (allPairs_size V))

def initialCost {m : ℕ} (x : Readout (Prepared m)) :=
  x.reads + x.value.gates + x.value.transfers

def initialLimit (t B : ℕ) (td : NiceTD V) :=
  inputLimit t B td + (producerLimit t td + Fintype.card V * (5*(vertexLog V+1))) +
    (readLimit t B td + readLimit t B td)

theorem initial_bound (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let x := prepareInput t B td a Q D
    initialCost x ≤ initialLimit t B td ∧
      x.value.visits ≤ td.nodeCount * 2^attemptBits (t+1) := by
  let m := td.introEdges.card
  let n := Nat.log 2 m + 1 + B
  obtain ⟨price,count⟩ := producer_bounds n m td (fun _ => (0 : Fin (t+1)))
  have tapeLe := source_length t B td
  simp only [initialCost,initialLimit,prepare_spec]
  exact ⟨Nat.add_le_add
    (Nat.add_le_add (input_length t B td a Q D) (Nat.add_le_add_right price _))
    (Nat.add_le_add tapeLe tapeLe),count⟩

def walkBill {m : ℕ} {α : Type} (x : Readout (Prepared m)) (z : Measured α) :=
  initialCost x + bill x.value.guard x.value.program z

def walkLimit (t B : ℕ) (td : NiceTD V) (extra : ℕ) :=
  initialLimit t B td + (extraLimit t td + fullAllowance t B td extra)

/-- Includes preparation once, then one initial solve and an entire
walk. Candidate visits are reported separately, since a visit has
no proved implementation cost in bits. -/
theorem walk_bounds (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let n := Nat.log 2 td.introEdges.card + 1 + B
    let x := prepareInput t B td a Q D
    let z := walk n x.value.guard x.value.program.value k
    x.value.visits ≤ td.nodeCount * 2^attemptBits (t+1) ∧
    (∀ i, walkBill x (z.unrank i) ≤ walkLimit t B td 9) ∧
    (∀ M, walkBill x (z.rank M) ≤ walkLimit t B td 6) := by
  obtain ⟨init,visits⟩ := initial_bound t B td a Q D
  obtain ⟨lo,hi⟩ := linked_bounds t B td a Q D k
  simp only [walkBill,walkLimit,prepare_spec] at init visits ⊢
  exact ⟨visits,fun i => Nat.add_le_add init (lo i),fun M => Nat.add_le_add init (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.input_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.initial_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.walk_bounds
