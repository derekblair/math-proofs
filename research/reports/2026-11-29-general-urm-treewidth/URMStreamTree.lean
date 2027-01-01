import URMStreamNode
import URMStreamPairs
import URMStreamCodes
import URMForestProducer

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open Linker.Template Linker.Producer Dense
variable {b k : ℕ}

/-- Each trial contributes a writer for both destinations. Collection
runs locally, while composing the child writers leaves the caller
free to choose any suffix for the entire description. -/
def produce (n m : ℕ) : Outline b k → Tally (Node b)
  | .leaf =>
    node 0 0 0 0 0 (leaf b ((k+1)+(k+1)) n m) (literal [false,false])
  | .add x c =>
    let a := produce n m c
    let gs := scanGroups a.value.rows fun u => introduceAt ((k+1)+(k+1)) n m x u
    node a.value.gates a.value.visits a.gates a.traffic a.control gs
      (before (literal [true,false]) a.value.script)
  | .drop x c =>
    let a := produce n m c
    let gs := scanGroups a.value.rows fun u => forgetAt ((k+1)+(k+1)) n m x u
    node a.value.gates a.value.visits a.gates a.traffic a.control gs
      (before (literal [true,false]) a.value.script)
  | .edge x y p c =>
    let a := produce n m c
    let e := orient k p.1 p.2
    let gs := scanGroups a.value.rows fun u => edgeAt n m e.value x y u
    node (a.value.gates+e.gates) a.value.visits a.gates a.traffic a.control gs
      (before (literal [true,false]) a.value.script)
  | .join l r =>
    let a := produce n m l
    let d := produce n m r
    let gs := scanBoth a.value.rows d.value.rows fun u v =>
      joinAt ((k+1)+(k+1)) n m u v
    node (a.value.gates+d.value.gates) (a.value.visits+d.value.visits)
      (a.gates+d.gates) (a.traffic+d.traffic) (a.control+d.control) gs
      (before (literal [true,true]) (before a.value.script d.value.script))

theorem produce_eq (n m : ℕ) (o : Outline b k) :
    produce n m o = reference (Forest.build n m o) := by
  induction o <;>
    simp_all only [produce,Forest.build,leaf_eq,introduceAt_eq,forgetAt_eq,edgeAt_eq,
      scanBoth_eq,joinAt_eq,scanGroups_eq] <;>
    apply node_eq <;> intro xs ys <;>
    simp only [reference,before_literal,tape,List.cons_append,List.nil_append,List.append_assoc]

/-- Count precisely the new bits, excluding the suffix. The statement
also fixes the order of the two children and of all action groups. -/
theorem write_eq (n m : ℕ) (o : Outline b k) (tail : List Bool) :
    (produce n m o).value.script tail =
      (tape (description n m o) ++ tail,(tape (description n m o)).length) := by
  simp only [produce_eq,reference,Forest.build_eq,storedResult,groups_spec,literal,
    Sequential.emit_spec]

theorem produce_bound (n m : ℕ) (o : Outline b k) :
    let z := produce n m o
    ScanBudget b (total (fun _ => 1) (openTree o) * TableTape.layerLimit b)
      z.value.visits z.gates z.traffic z.control := by
  rw [produce_eq]
  exact Forest.build_bound n m o

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.produce_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.write_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.produce_bound
