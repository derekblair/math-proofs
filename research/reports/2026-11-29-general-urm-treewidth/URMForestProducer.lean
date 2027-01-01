import URMTableStore
import URMForestInsertBatch
import URMTableChildVisits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Linker Linker.Producer Dense
variable {b k : ℕ}

/-- Accumulate gates, transfers and loop observations separately from
the original counters. A join builds each child once, then scans the
right table once per decoded left row. -/
def build (n m : ℕ) : Outline b k → Tally (Compiled b ((k+1)+(k+1)) n m)
  | .leaf => close 0 0 0 0 0 ⟨startGroup b ((k+1)+(k+1)) n m,0,0,0⟩ Script.leaf
  | .add x c =>
    let a := build n m c
    let g := TableTape.readStore a.value.rows (insertBatch ((k+1)+(k+1)) n m x)
    close a.value.gates a.value.visits a.gates a.traffic a.control g (Script.one a.value.data)
  | .drop x c =>
    let a := build n m c
    let g := TableTape.readStore a.value.rows (dropBatch ((k+1)+(k+1)) n m x)
    close a.value.gates a.value.visits a.gates a.traffic a.control g (Script.one a.value.data)
  | .edge x y p c =>
    let a := build n m c
    let e := orient k p.1 p.2
    let g := TableTape.readStore a.value.rows (edgeBatch n m e.value x y)
    close (a.value.gates+e.gates) a.value.visits a.gates a.traffic a.control g
      (Script.one a.value.data)
  | .join l r =>
    let a := build n m l
    let d := build n m r
    let g := TableTape.readStore a.value.rows fun u =>
      TableTape.readStore d.value.rows (joinBatch ((k+1)+(k+1)) n m u)
    close (a.value.gates+d.value.gates) (a.value.visits+d.value.visits)
      (a.gates+d.gates) (a.traffic+d.traffic) (a.control+d.control) g
      (Script.two a.value.data d.value.data)

theorem build_eq (n m : ℕ) (o : Outline b k) :
    (build n m o).value = storedResult (produceGroups n m o) := by
  induction o <;>
    simp_all only [build,produceGroups,close_eq,storedResult,TableTape.readStore_value,
      insertBatch_eq,dropBatch_eq,edgeBatch_eq,joinBatch_eq]

theorem rows_good (m : ℕ) (t : Tree b) : ∀ u ∈ keys m t, Good u := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  exact table_good (base m : Word m) t p hp

theorem rows_length (m : ℕ) (t : Tree b) : (keys m t).length ≤ states b := by
  rw [keys,List.length_map]
  exact table_length (base m : Word m) t

open TableTape.Child

theorem read_inner (m : ℕ) (t : Tree b) {α : Type} (step : State b → Tally (BranchGroup b α))
    (ok : ∀ x, Good x → Within (step x)) :
    Scanned (TableTape.positions b 0) (TableTape.extra 0 (twice TableTape.Raw.carries (keys m t))
      (TableTape.readStore (TableTape.packed (keys m t)) step)) := by
  have h (x : State b) (hx : Good x) : Scanned 0 (TableTape.extra 0 0 (step x)) := by
    simpa only [Scanned,TableTape.extra,zero_add] using (ok x hx).scanned
  simpa only [mul_zero,add_zero] using
    TableTape.readStore_bound _ step 0 (rows_good m t) (rows_length m t) h

theorem read_child (m : ℕ) (t : Tree b) {α : Type} (step : State b → Tally (BranchGroup b α))
    (ok : ∀ x, Good x → Within (step x)) :
    Scanned (TableTape.nodeLimit b) (TableTape.extra 0 (twice TableTape.Raw.carries (keys m t))
      (TableTape.readStore (TableTape.packed (keys m t)) step)) :=
  ScanBudget.mono (TableTape.single_limit b) (read_inner m t step ok)

theorem read_children (m : ℕ) (l r : Tree b) {α : Type}
    (step : State b → State b → Tally (BranchGroup b α))
    (ok : ∀ x y, Good x → Good y → Within (step x y)) :
    Scanned (TableTape.nodeLimit b)
      (TableTape.extra 0 (scans m (twice TableTape.Raw.carries) (.join l r))
        (TableTape.readStore (TableTape.packed (keys m l)) fun x =>
          TableTape.readStore (TableTape.packed (keys m r)) (step x))) :=
  ScanBudget.mono (TableTape.joint_limit b)
    (TableTape.readStore_bound _ (fun x => TableTape.readStore (TableTape.packed (keys m r)) (step x))
      (twice TableTape.Raw.carries (keys m r))
      (rows_good m l) (rows_length m l) fun x hx =>
      read_inner m r (step x) fun y hy => ok x y hx hy)

/-- Reserve both passes of every child scan and one raw countdown
plus three output tag generations per emission within the original table positions. -/
theorem build_all_carries (n m : ℕ) (o : Outline b k) :
    Bounded (total (fun _ => 1) (openTree o) * TableTape.layerLimit b) (build n m o)
      (total (TableTape.Child.nodeTests m) (openTree o)) := by
  induction o with
  | leaf =>
    simp only [build,openTree,total,one_mul]
    rw [← zero_add (TableTape.layerLimit b),← zero_add (TableTape.Child.nodeTests m (.empty : Tree b))]
    apply close_bound .empty (reserve := 0)
    · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    · exact congrArg BranchGroup.states (start_layer b ((k+1)+(k+1)) n m)
  | add x c ih =>
    simp only [build,openTree,total,add_mul,one_mul]
    apply close_bound (.add x (openTree c))
    · exact ih
    · simp only [build_eq,storedResult,groups_spec]
      exact read_child _ _ _ (insert_bound _ _ _ _)
    · simp only [build_eq,storedResult,groups_spec,TableTape.readStore_value,
        insertBatch_eq,add_layer,layer]
  | drop x c ih =>
    simp only [build,openTree,total,add_mul,one_mul]
    apply close_bound (.drop x (openTree c))
    · exact ih
    · simp only [build_eq,storedResult,groups_spec]
      exact read_child _ _ _ (drop_bound _ _ _ _)
    · simp only [build_eq,storedResult,groups_spec,TableTape.readStore_value,
        dropBatch_eq,drop_layer,layer]
  | edge x y p c ih =>
    simp only [build,openTree,total,add_mul,one_mul]
    apply close_bound (.edge x y false true 0 (openTree c))
    · exact ih
    · simp only [build_eq,storedResult,groups_spec]
      exact read_child _ _ _ (edge_bound _ _ _ _ _)
    · simp only [build_eq,storedResult,groups_spec,TableTape.readStore_value,
        edgeBatch_eq,edge_layer,layer]
  | join l r il ir =>
    simp only [build,openTree,total,add_mul,one_mul]
    apply close_bound (.join (openTree l) (openTree r))
    · unfold Bounded at il ir
      have sum := ScanBudget.add il ir
      simpa only [add_assoc,add_left_comm,add_comm] using sum
    · simp only [build_eq,storedResult,groups_spec]
      exact read_children _ _ _ (joinBatch ((k+1)+(k+1)) n m) (join_bound _ _ _)
    · simp only [build_eq,storedResult,groups_spec,TableTape.readStore_value,
        joinBatch_eq,join_layer,layer]

theorem build_with_carries (n m : ℕ) (o : Outline b k) :
    Bounded (total (fun _ => 1) (openTree o) * TableTape.layerLimit b) (build n m o)
      (total (TableTape.Raw.nodeTests m) (openTree o)) := by
  obtain ⟨g,t,c⟩ := build_all_carries n m o
  have le := TableTape.Child.total_le (TableTape.Raw.nodeTests m) (TableTape.Child.nodeTests m)
    (fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (openTree o)
  exact ⟨g,t,(Nat.add_le_add_left le _).trans c⟩

theorem build_bound (n m : ℕ) (o : Outline b k) :
    Bounded (total (fun _ => 1) (openTree o) * TableTape.layerLimit b) (build n m o) := by
  obtain ⟨g,t,c⟩ := build_with_carries n m o
  exact ⟨g,t,(Nat.le_add_right _ _).trans c⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.build_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rows_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rows_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.read_inner
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.read_child
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.read_children
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.build_all_carries
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.build_with_carries
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.build_bound
