import URMForestAcross
import URMForestInsertBatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Linker Linker.Producer Dense
variable {b k : ℕ}

/-- Accumulate trial gates and code transfers separately. The original producer's
counters and the entire script can then be compared without erasure. -/
def build (n m : ℕ) : Outline b k → Tally (Generated b ((k+1)+(k+1)) n m)
  | .leaf => ⟨closeNode 0 0 (startGroup b ((k+1)+(k+1)) n m) Script.leaf,0,0⟩
  | .add x c =>
    let a := build n m c
    let g := batches a.value.rows (insertBatch ((k+1)+(k+1)) n m x)
    close a.value.gates a.value.visits a.gates a.traffic g (Script.one a.value.data)
  | .drop x c =>
    let a := build n m c
    let g := batches a.value.rows (dropBatch ((k+1)+(k+1)) n m x)
    close a.value.gates a.value.visits a.gates a.traffic g (Script.one a.value.data)
  | .edge x y p c =>
    let a := build n m c
    let e := orient k p.1 p.2
    let g := batches a.value.rows (edgeBatch n m e.value x y)
    close (a.value.gates+e.gates) a.value.visits a.gates a.traffic g (Script.one a.value.data)
  | .join l r =>
    let a := build n m l
    let d := build n m r
    let g := batches a.value.rows fun u =>
      batches d.value.rows (joinBatch ((k+1)+(k+1)) n m u)
    close (a.value.gates+d.value.gates) (a.value.visits+d.value.visits)
      (a.gates+d.gates) (a.traffic+d.traffic) g (Script.two a.value.data d.value.data)

theorem build_eq (n m : ℕ) (o : Outline b k) :
    (build n m o).value = produceGroups n m o := by
  induction o <;>
    simp_all only [build,produceGroups,close,batches_value,insertBatch_eq,
      dropBatch_eq,edgeBatch_eq,joinBatch_eq]

theorem rows_good (n m : ℕ) (o : Outline b k) :
    ∀ u ∈ (build n m o).value.rows, Good u := by
  rw [build_eq,groups_spec]
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (show u ∈ keys m (openTree o) from hu)
  exact table_good (base m : Word m) (openTree o) p hp

theorem build_bound (n m : ℕ) (o : Outline b k) : Bounded (build n m o) := by
  induction o with
  | leaf => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | add x c ih =>
    rw [build]
    apply close_bound
    · exact ih
    · apply batches_bound _ _ (rows_good n m c)
      exact insert_bound _ _ _ _
  | drop x c ih =>
    rw [build]
    apply close_bound
    · exact ih
    · apply batches_bound _ _ (rows_good n m c)
      exact drop_bound _ _ _ _
  | edge x y p c ih =>
    rw [build]
    apply close_bound
    · exact ih
    · apply batches_bound _ _ (rows_good n m c)
      exact edge_bound _ _ _ _ _
  | join l r il ir =>
    rw [build]
    apply close_bound
    · simp only [add_mul]
      exact ⟨Nat.add_le_add il.1 ir.1,Nat.add_le_add il.2 ir.2⟩
    · apply batches_bound _ _ (rows_good n m l)
      intro u hu
      exact batches_bound _ _ (rows_good n m r) (fun v hv => join_bound _ _ _ u v hu hv)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.build_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rows_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.build_bound
