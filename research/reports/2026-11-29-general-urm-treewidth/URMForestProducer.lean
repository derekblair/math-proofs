import URMForestAcross
import URMForestInsertBatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Linker Linker.Producer Dense
variable {b k : ℕ}

/-- Accumulate gates, transfers and loop observations separately from
the original counters. A join builds each child once, then scans the
right table once per decoded left row. -/
def build (n m : ℕ) : Outline b k → Tally (Generated b ((k+1)+(k+1)) n m)
  | .leaf => ⟨closeNode 0 0 (startGroup b ((k+1)+(k+1)) n m) Script.leaf,0,0,0⟩
  | .add x c =>
    let a := build n m c
    let g := scanBatches a.value.rows (insertBatch ((k+1)+(k+1)) n m x)
    close a.value.gates a.value.visits a.gates a.traffic a.control g (Script.one a.value.data)
  | .drop x c =>
    let a := build n m c
    let g := scanBatches a.value.rows (dropBatch ((k+1)+(k+1)) n m x)
    close a.value.gates a.value.visits a.gates a.traffic a.control g (Script.one a.value.data)
  | .edge x y p c =>
    let a := build n m c
    let e := orient k p.1 p.2
    let g := scanBatches a.value.rows (edgeBatch n m e.value x y)
    close (a.value.gates+e.gates) a.value.visits a.gates a.traffic a.control g
      (Script.one a.value.data)
  | .join l r =>
    let a := build n m l
    let d := build n m r
    let g := scanBatches a.value.rows fun u =>
      scanBatches d.value.rows (joinBatch ((k+1)+(k+1)) n m u)
    close (a.value.gates+d.value.gates) (a.value.visits+d.value.visits)
      (a.gates+d.gates) (a.traffic+d.traffic) (a.control+d.control) g
      (Script.two a.value.data d.value.data)

theorem build_eq (n m : ℕ) (o : Outline b k) :
    (build n m o).value = produceGroups n m o := by
  induction o <;>
    simp_all only [build,produceGroups,close,scanBatches_value,insertBatch_eq,
      dropBatch_eq,edgeBatch_eq,joinBatch_eq]

theorem rows_good (n m : ℕ) (o : Outline b k) :
    ∀ u ∈ (build n m o).value.rows, Good u := by
  rw [build_eq,groups_spec]
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (show u ∈ keys m (openTree o) from hu)
  exact table_good (base m : Word m) (openTree o) p hp

theorem rows_length (n m : ℕ) (o : Outline b k) :
    (build n m o).value.rows.length ≤ states b := by
  simp only [build_eq,groups_spec,keys,List.length_map]
  exact table_length (base m : Word m) (openTree o)

/-- The gate bound still uses only candidate visits. The supplementary
allowance uses the number of nodes of the actual decoded outline. -/
theorem build_bound (n m : ℕ) (o : Outline b k) :
    Bounded (total (fun _ => 1) (openTree o) * TableTape.nodeLimit b) (build n m o) := by
  induction o with
  | leaf => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | add x c ih =>
    simp only [build,openTree,total,add_mul,one_mul]
    apply close_bound
    · exact ih
    · apply single_bound _ _ (rows_good n m c) (rows_length n m c)
      exact insert_bound _ _ _ _
  | drop x c ih =>
    simp only [build,openTree,total,add_mul,one_mul]
    apply close_bound
    · exact ih
    · apply single_bound _ _ (rows_good n m c) (rows_length n m c)
      exact drop_bound _ _ _ _
  | edge x y p c ih =>
    simp only [build,openTree,total,add_mul,one_mul]
    apply close_bound
    · exact ih
    · apply single_bound _ _ (rows_good n m c) (rows_length n m c)
      exact edge_bound _ _ _ _ _
  | join l r il ir =>
    simp only [build,openTree,total,add_mul,one_mul]
    apply close_bound
    · unfold Bounded at il ir
      exact ScanBudget.add il ir
    · exact pair_bound _ _ (joinBatch ((k+1)+(k+1)) n m)
        (rows_good n m l) (rows_good n m r) (rows_length n m l) (rows_length n m r)
        (join_bound _ _ _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.build_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rows_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rows_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.build_bound
