import URMEmitStore
import URMForestInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit

open URMTreewidth Linker Linker.Producer
variable {b k : ℕ}

/-- Account for the join component inside the producer's gate
tally. Unary layers still pay their original nonnegative bills. -/
theorem tree_bound (n m : ℕ) (o : Outline b k) :
    total (localWork m) (openTree o) ≤ 34*(Forest.build n m o).gates := by
  induction o with
  | leaf =>
    simp only [openTree,total,localWork]
    exact Nat.zero_le _
  | add x c ih | drop x c ih =>
    simp only [openTree,total,localWork,Forest.build,Forest.close]
    omega
  | edge x y p c ih =>
    simp only [openTree,total,localWork,Forest.build,Forest.close]
    omega
  | join l r il ir =>
    have here := store_bound ((k+1)+(k+1)) n m (keys m (openTree l)) (keys m (openTree r))
    simp only [openTree,total,localWork,Forest.build,Forest.close,build_eq,storedResult,groups_spec]
    omega

theorem stream_bound (n m : ℕ) (o : Outline b k) :
    total (localWork m) (openTree o) ≤ 34*(Stream.produce n m o).gates := by
  rw [Stream.produce_eq]
  exact tree_bound n m o

/-- Both bounds apply to the tree decoded from the actual word.
The passes that supply the payload heads and clock are excluded. -/
theorem decoded_bound (t B N q m : ℕ) (xs : List Bool) :
    let u := decoded t N (Nat.log 2 q) xs
    let w := total (localWork m) u
    w ≤ 34*(Forest.read t B N q m xs).gates ∧
      w ≤ total (fun _ => 1) u * layerWork (t+1) := by
  let z := slotInput t N q xs
  let c := readOutline t (Nat.log 2 q) N z.1
  exact ⟨stream_bound (Nat.log 2 m + 1 + B) m c.value,
    total_bound _ _ (local_cap m) _⟩

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem named_bound (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    let xs := Allocation.namedInput B td a Q D
    let u := decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs
    let w := total (localWork td.introEdges.card) u
    w ≤ 34*(Forest.prepare t B td a Q D).gates ∧
      w ≤ td.nodeCount * layerWork (t+1) := by
  simpa only [Forest.prepare,decoded_nodes valid B a Q D] using
    decoded_bound t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.tree_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.stream_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.decoded_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.named_bound
