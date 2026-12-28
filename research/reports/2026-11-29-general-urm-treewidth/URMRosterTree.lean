import URMRosterPacked

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open URMTreewidth Linker Linker.Producer

variable {b k : ℕ}

def onAdd (xs : List (State b)) :=
  (xs.map fun x => unaryWork x.2.2).sum

def onJoin (xs ys : List (State b)) :=
  (xs.map fun x => (ys.map fun y => binaryWork x.2.2 y.2.2).sum).sum

theorem add_bound (w n m : ℕ) (i : Fin b) (xs : List (State b)) :
    onAdd xs ≤ 34*(TableTape.readStore (TableTape.packed xs) (insertBatch w n m i)).gates := by
  rw [TableTape.readStore_eq]
  simp only [TableTape.extra,onAdd]
  apply Emit.batch_bound
  intro x
  rw [insertBatch_eq]
  have h := unary_le x.2.2
  change unaryWork x.2.2 ≤ 34*(insertCharge x.2.2 + _)
  omega

theorem join_bound (w n m : ℕ) (xs ys : List (State b)) :
    onJoin xs ys ≤ 34*(TableTape.readStore (TableTape.packed xs) fun x =>
      TableTape.readStore (TableTape.packed ys) (joinBatch w n m x)).gates := by
  rw [TableTape.readStore_pair]
  simp only [TableTape.extra,onJoin]
  apply Emit.batch_bound
  intro x
  apply Emit.batch_bound
  intro y
  rw [joinBatch_eq]
  have h := binary_le x.2.2 y.2.2
  change binaryWork x.2.2 y.2.2 ≤ 34*Forest.joinPrice x y
  unfold Forest.joinPrice
  omega

/-- Reserve even an occupied insertion slot's entire proposal stream.
The route to the cached compatibility bit has its own pair account. -/
def localWork (m : ℕ) : Tree b → ℕ
  | .add _ c => onAdd (keys m c)
  | .join l r => onJoin (keys m l) (keys m r)
  | _ => 0

theorem tree_bound (n m : ℕ) (o : Outline b k) :
    total (localWork m) (openTree o) ≤ 34*(Forest.build n m o).gates := by
  induction o with
  | leaf =>
    simp only [openTree,total,localWork]
    exact Nat.zero_le _
  | add x c ih =>
    have here := add_bound ((k+1)+(k+1)) n m x (keys m (openTree c))
    simp only [openTree,total,localWork,Forest.build,Forest.close,build_eq,storedResult,groups_spec]
    omega
  | drop x c ih =>
    simp only [openTree,total,localWork,Forest.build,Forest.close]
    omega
  | edge x y p c ih =>
    simp only [openTree,total,localWork,Forest.build,Forest.close]
    omega
  | join l r il ir =>
    have here := join_bound ((k+1)+(k+1)) n m (keys m (openTree l)) (keys m (openTree r))
    simp only [openTree,total,localWork,Forest.build,Forest.close,build_eq,storedResult,groups_spec]
    omega

theorem stream_bound (n m : ℕ) (o : Outline b k) :
    total (localWork m) (openTree o) ≤ 34*(Stream.produce n m o).gates := by
  rw [Stream.produce_eq]
  exact tree_bound n m o

theorem decoded_bound (t B N q m : ℕ) (xs : List Bool) :
    total (localWork m) (decoded t N (Nat.log 2 q) xs) ≤
      34*(Forest.read t B N q m xs).gates := by
  let z := slotInput t N q xs
  let c := readOutline t (Nat.log 2 q) N z.1
  exact stream_bound (Nat.log 2 m + 1 + B) m c.value

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.add_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.join_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.tree_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.stream_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.decoded_bound
