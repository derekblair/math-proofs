import URMStreamWordBatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open Linker.Producer Dense
variable {b k : ℕ}

/-- The child tapes and script writers here come from the word
implementation. The reference producer occurs only in the proof
of equality. A join pays for each child's construction once. -/
def wordProduce (n m : ℕ) : (o : Outline b k) →
    Priced (produce n m o) (total (TableTape.nodeWidth m) (openTree o))
  | .leaf =>
    let z := wordNode m .empty 0 0 0 0 0 0 (leaf b ((k+1)+(k+1)) n m)
      (literal [false,false]) (leaf_stack _ _ _ _)
    ⟨z.val,by rw [z.property,zero_add,produce,openTree,total]⟩
  | .add x c =>
    let p := wordProduce n m c
    let a := p.val.value
    let gs := scanGroups a.value.rows (introduceAt ((k+1)+(k+1)) n m x)
    let z := wordNode m (.add x (openTree c)) p.val.gates
      a.value.gates a.value.visits a.gates a.traffic a.control gs
      (before (literal [true,false]) a.value.script) (by
        simp only [gs,a,p.property]
        exact add_stack _ _ _ _ _)
    ⟨z.val,by rw [z.property]; simp only [gs,a,p.property,produce,openTree,total]⟩
  | .drop x c =>
    let p := wordProduce n m c
    let a := p.val.value
    let gs := scanGroups a.value.rows (forgetAt ((k+1)+(k+1)) n m x)
    let z := wordNode m (.drop x (openTree c)) p.val.gates
      a.value.gates a.value.visits a.gates a.traffic a.control gs
      (before (literal [true,false]) a.value.script) (by
        simp only [gs,a,p.property]
        exact drop_stack _ _ _ _ _)
    ⟨z.val,by rw [z.property]; simp only [gs,a,p.property,produce,openTree,total]⟩
  | .edge x y e c =>
    let p := wordProduce n m c
    let a := p.val.value
    let u := orient k e.1 e.2
    let gs := scanGroups a.value.rows (edgeAt n m u.value x y)
    let z := wordNode m (.edge x y false true 0 (openTree c)) p.val.gates
      (a.value.gates+u.gates) a.value.visits a.gates a.traffic a.control gs
      (before (literal [true,false]) a.value.script) (by
        simp only [gs,a,p.property]
        exact edge_stack _ _ _ _ _ _)
    ⟨z.val,by rw [z.property]; simp only [gs,a,u,p.property,produce,openTree,total]⟩
  | .join l r =>
    let p := wordProduce n m l
    let q := wordProduce n m r
    let a := p.val.value
    let d := q.val.value
    let gs := scanBoth a.value.rows d.value.rows (joinAt ((k+1)+(k+1)) n m)
    let z := wordNode m (.join (openTree l) (openTree r)) (p.val.gates+q.val.gates)
      (a.value.gates+d.value.gates) (a.value.visits+d.value.visits)
      (a.gates+d.gates) (a.traffic+d.traffic) (a.control+d.control) gs
      (before (literal [true,true]) (before a.value.script d.value.script)) (by
        simp only [gs,a,d,p.property,q.property]
        exact join_stack _ _ _ _ _)
    ⟨z.val,by rw [z.property]; simp only [gs,a,d,p.property,q.property,produce,openTree,total]⟩

theorem wordProduce_eq (n m : ℕ) (o : Outline b k) :
    (wordProduce n m o).val = ⟨produce n m o,total (TableTape.nodeWidth m) (openTree o)⟩ :=
  (wordProduce n m o).property

theorem wordProduce_bound (n m : ℕ) (o : Outline b k) :
    (wordProduce n m o).val.gates ≤
      TableTape.widthLimit b * (total (fun _ => 1) (openTree o) * 2^(attemptBits b+attemptBits b)) := by
  rw [wordProduce_eq,mul_left_comm]
  exact total_bound _ _ (TableTape.nodeWidth_bound m) (openTree o)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.wordProduce_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.wordProduce_bound
