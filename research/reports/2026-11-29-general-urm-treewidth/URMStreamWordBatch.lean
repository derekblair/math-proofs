import URMStreamWordNode

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open Linker.Producer
variable {b k : ℕ}

/-- These are facts about the stack writers, before collection.
Only here do we use the output states of the reference batches. -/
theorem leaf_stack (b w n m : ℕ) :
    (leaf b w n m).value.out.stack = stacked (rawStates m (.empty : Tree b)) := by
  rw [leaf_eq]
  simp only [view,block,start_layer,layer]

theorem add_stack (w n m : ℕ) (x : Fin b) (o : Outline b k) :
    (scanGroups (produce n m o).value.rows (fun u => introduceAt w n m x u)).value.out.stack =
      stacked (rawStates m (.add x (openTree o))) := by
  simp only [produce_rows,introduceAt_eq,scanGroups_eq]
  simp only [view,block,TableTape.readStore_value,insertBatch_eq,add_layer,layer]

theorem drop_stack (w n m : ℕ) (x : Fin b) (o : Outline b k) :
    (scanGroups (produce n m o).value.rows (fun u => forgetAt w n m x u)).value.out.stack =
      stacked (rawStates m (.drop x (openTree o))) := by
  simp only [produce_rows,forgetAt_eq,scanGroups_eq]
  simp only [view,block,TableTape.readStore_value,dropBatch_eq,drop_layer,layer]

theorem edge_stack {w : ℕ} (n m : ℕ) (e : Bus w) (x y : Fin b) (o : Outline b k) :
    (scanGroups (produce n m o).value.rows (fun u => edgeAt n m e x y u)).value.out.stack =
      stacked (rawStates m (.edge x y false true 0 (openTree o))) := by
  simp only [produce_rows,edgeAt_eq,scanGroups_eq]
  simp only [view,block,TableTape.readStore_value,edgeBatch_eq,edge_layer,layer]

theorem join_stack (w n m : ℕ) (l r : Outline b k) :
    (scanBoth (produce n m l).value.rows (produce n m r).value.rows
      (fun u v => joinAt w n m u v)).value.out.stack =
      stacked (rawStates m (.join (openTree l) (openTree r))) := by
  simp only [produce_rows,joinAt_eq,scanBoth_eq,scanGroups_eq]
  simp only [view,block,TableTape.readStore_value,joinBatch_eq,join_layer,layer]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.leaf_stack
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.add_stack
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.drop_stack
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.edge_stack
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.join_stack
