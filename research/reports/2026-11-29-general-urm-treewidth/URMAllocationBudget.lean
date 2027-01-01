import URMAllocationSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
open URMTreewidth Dense Sequential Producer

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def treeLimit (td : NiceTD V) := td.nodeCount * (2+2*(vertexLog V+1))

theorem named_length (td : NiceTD V) : (treeBits (named td)).length ≤ treeLimit td := by
  have le := tree_length (named td) (Nat.succ_pos _)
  rw [named_nodes] at le
  exact le

theorem input_bound (B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let n := Nat.log 2 td.introEdges.card + 1 + B
    let q := Fintype.card V
    (namedInput B td a Q D).length ≤ treeLimit td + q*q*((2+(n+1))+2) := by
  simp only [namedInput,List.length_append,dense_length]
  exact Nat.add_le_add (named_length td) (Nat.mul_le_mul_right _ (allPairs_size V))

def overheadLimit (t : ℕ) (td : NiceTD V) :=
  let b := t+1
  let N := td.nodeCount
  treeLimit td + N * gateLimit b (vertexLog V+1) + N * (b+b) +
    N * outlineWidth t (vertexLog V)

theorem overhead_bound (t : ℕ) (td : NiceTD V) : overheadCost t td ≤ overheadLimit t td := by
  have gates := gate_bound (t+1) (named td)
  have probes := probe_bound (named td) (blank (t+1) (vertexLog V+1))
  rw [named_nodes] at gates probes
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (named_length td) gates) probes)
    (outline_length td (fun _ => (0 : Fin (t+1))))

def cost {m : ℕ} {α : Type} (x : Run m) (z : Measured α) :=
  x.overhead + walkBill x.result z

/-- The allocation cost is paid once. The slotted prefix is written
here and read in the producer's bill. Dense records are read once. -/
theorem named_bounds (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let n := Nat.log 2 td.introEdges.card + 1 + B
    let x := prepare t B td a Q D
    let p := x.result.value
    let z := walk n p.guard p.program.value k
    p.visits ≤ td.nodeCount * 2^attemptBits (t+1) ∧
    (∀ i, cost x (z.unrank i) ≤ overheadLimit t td + walkLimit t B td 9) ∧
    (∀ M, cost x (z.rank M) ≤ overheadLimit t td + walkLimit t B td 6) := by
  obtain ⟨visits,lo,hi⟩ := walk_bounds t B td a Q D k
  simp only [cost,prepare_eq valid]
  exact ⟨visits,fun i => Nat.add_le_add (overhead_bound t td) (lo i),
    fun M => Nat.add_le_add (overhead_bound t td) (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.named_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.input_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.overhead_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.named_bounds
