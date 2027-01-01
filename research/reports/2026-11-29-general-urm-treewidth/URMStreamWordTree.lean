import URMStreamWordBatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open Linker.Producer Dense
variable {b k : ℕ}

/-- The child tapes and script writers here come from the word
implementation. The reference producer occurs only in the proof
of equality. A join pays for each child's construction once. -/
def wordProduce (n m : ℕ) : (o : Outline b k) →
    Priced (produce n m o) (total (readerGates m) (openTree o))
      (total (TableTape.Child.nodeTests m) (openTree o))
  | .leaf =>
    let z := wordNode m .empty 0 0 0 0 0 0 0 (leaf b ((k+1)+(k+1)) n m)
      (literal [false,false]) (leaf_stack _ _ _ _)
    ⟨z.val,by
      rw [z.property]
      simp only [zero_add,produce,openTree,total,
        readerGates,TableTape.Child.nodeGates,TableTape.Child.nodeTests,TableTape.Child.scans,add_assoc]⟩
  | .add x c =>
    let p := wordProduce n m c
    let a := p.val.value
    let gs := (wordKeep (childSource n m c p) (rows_good m (openTree c))
      (introduceAt ((k+1)+(k+1)) n m x)).1
    let z := wordNode m (.add x (openTree c))
      (p.val.gates+gs.gates) (p.val.tests+gs.tests)
      a.value.gates a.value.visits a.gates a.traffic a.control gs.value
      (before (literal [true,false]) a.value.script) (by
        simp only [gs,wordKeep_eq,childSource,a,p.property]
        exact add_stack _ _ _ _ _)
    ⟨z.val,by
      rw [z.property]
      simp only [gs,wordKeep_eq,childSource,a,p.property,produce,openTree,total,
        readerGates,TableTape.Child.nodeGates,TableTape.Child.nodeTests,TableTape.Child.scans,add_assoc]⟩
  | .drop x c =>
    let p := wordProduce n m c
    let a := p.val.value
    let gs := (wordKeep (childSource n m c p) (rows_good m (openTree c))
      (forgetAt ((k+1)+(k+1)) n m x)).1
    let z := wordNode m (.drop x (openTree c))
      (p.val.gates+gs.gates) (p.val.tests+gs.tests)
      a.value.gates a.value.visits a.gates a.traffic a.control gs.value
      (before (literal [true,false]) a.value.script) (by
        simp only [gs,wordKeep_eq,childSource,a,p.property]
        exact drop_stack _ _ _ _ _)
    ⟨z.val,by
      rw [z.property]
      simp only [gs,wordKeep_eq,childSource,a,p.property,produce,openTree,total,
        readerGates,TableTape.Child.nodeGates,TableTape.Child.nodeTests,TableTape.Child.scans,add_assoc]⟩
  | .edge x y e c =>
    let p := wordProduce n m c
    let a := p.val.value
    let u := orient k e.1 e.2
    let gs := (wordKeep (childSource n m c p) (rows_good m (openTree c))
      (edgeAt n m u.value x y)).1
    let z := wordNode m (.edge x y false true 0 (openTree c))
      (p.val.gates+gs.gates) (p.val.tests+gs.tests)
      (a.value.gates+u.gates) a.value.visits a.gates a.traffic a.control gs.value
      (before (literal [true,false]) a.value.script) (by
        simp only [gs,wordKeep_eq,childSource,a,p.property]
        exact edge_stack _ _ _ _ _ _)
    ⟨z.val,by
      rw [z.property]
      simp only [gs,wordKeep_eq,childSource,a,u,p.property,produce,openTree,total,
        readerGates,TableTape.Child.nodeGates,TableTape.Child.nodeTests,TableTape.Child.scans,add_assoc]⟩
  | .join l r =>
    let p := wordProduce n m l
    let q := wordProduce n m r
    let a := p.val.value
    let d := q.val.value
    let gs := wordBoth (childSource n m l p) (childSource n m r q)
      (rows_good m (openTree l)) (rows_good m (openTree r)) (joinAt ((k+1)+(k+1)) n m)
    let z := wordNode m (.join (openTree l) (openTree r))
      (p.val.gates+q.val.gates+gs.gates) (p.val.tests+q.val.tests+gs.tests)
      (a.value.gates+d.value.gates) (a.value.visits+d.value.visits)
      (a.gates+d.gates) (a.traffic+d.traffic) (a.control+d.control) gs.value
      (before (literal [true,true]) (before a.value.script d.value.script)) (by
        simp only [gs,wordBoth_eq,childSource,a,d,p.property,q.property]
        exact join_stack _ _ _ _ _)
    ⟨z.val,by
      rw [z.property]
      simp only [gs,wordBoth_eq,childSource,a,d,p.property,q.property,produce,openTree,total,
        readerGates,TableTape.Child.nodeGates,TableTape.Child.nodeTests,TableTape.Child.scans,add_assoc]⟩

theorem wordProduce_eq (n m : ℕ) (o : Outline b k) :
    (wordProduce n m o).val = ⟨produce n m o,total (readerGates m) (openTree o),
      total (TableTape.Child.nodeTests m) (openTree o)⟩ :=
  (wordProduce n m o).property

theorem readerGates_bound (m : ℕ) (t : Tree b) :
    readerGates m t ≤ arithmeticLimit b * 2^attemptBits b +
      TableTape.widthLimit b * 2^(attemptBits b+attemptBits b) := by
  have old := Nat.add_le_add (TableTape.Raw.nodeCost_bound m t) (TableTape.nodeWidth_bound m t)
  exact (Nat.add_le_add (Nat.add_le_add (TableTape.Child.node_bound m t) old)
    (TableTape.Tags.node_bound m t)).trans (le_of_eq (by unfold arithmeticLimit; ring))

theorem readerGates_total (m : ℕ) (t : Tree b) :
    total (readerGates m) t ≤
      total (localVisits (base m : Word m)) t * (arithmeticLimit b) +
        TableTape.widthLimit b * (total (fun _ => 1) t * 2^(attemptBits b+attemptBits b)) := by
  have split : total (readerGates m) t =
      total (TableTape.Child.nodeGates m) t +
        (total (TableTape.Raw.nodeCost m) t + total (TableTape.nodeWidth m) t) +
        total (TableTape.Tags.nodeGates m) t := by
    induction t <;> simp_all only [total,readerGates,collectionGates] <;> omega
  rw [split]
  have old := Nat.add_le_add (TableTape.Raw.total_visits m t)
    (total_bound _ _ (TableTape.nodeWidth_bound m) t)
  exact (Nat.add_le_add (Nat.add_le_add (TableTape.Child.tree_gates m t) old)
    (TableTape.Tags.tree_gates m t)).trans (le_of_eq (by unfold arithmeticLimit; ring))

theorem wordProduce_bound (n m : ℕ) (o : Outline b k) :
    let z := (wordProduce n m o).val
    let N := total (fun _ => 1) (openTree o)
    z.gates ≤ z.value.value.visits * (arithmeticLimit b) +
      TableTape.widthLimit b * (N * 2^(attemptBits b+attemptBits b)) ∧
    ScanBudget b (N * TableTape.layerLimit b) z.value.value.visits z.value.gates
      z.value.traffic (z.value.control+z.tests) := by
  rw [wordProduce_eq]
  constructor
  · simp only [produce_eq,reference,build_eq,storedResult,groups_spec]
    exact readerGates_total m (openTree o)
  · rw [produce_eq]
    exact build_all_carries n m o

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.wordProduce_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.readerGates_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.readerGates_total
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.wordProduce_bound
