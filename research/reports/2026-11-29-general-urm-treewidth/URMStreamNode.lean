import URMStreamEdges

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open KeyBits.Canon Linker.Template Linker.Producer
open Linker (Script)
variable {α : Type} {b w n m : ℕ}

/-- Apply the pending pushes to a fresh stop, then consume the
resulting bits. The origin of the stack is used only in Prop. -/
def drainStack (x : Stack b) : Tally (TableTape.Store b) :=
  let w := x.val [false]
  let z := TableTape.drain b w.1 ⟨[false],0,2,0⟩
  let ok : TableTape.Prefix b z.value := by
    obtain ⟨xs,h⟩ := x.property
    change TableTape.Prefix b
      (TableTape.drain b (x.val [false]).1 ⟨[false],0,2,0⟩).value
    rw [h]
    exact (TableTape.publish xs).value.property
  ⟨⟨z.value,ok⟩,z.gates,w.2+z.traffic,z.control⟩

theorem drainStack_eq (xs : List (State b)) :
    drainStack (stacked xs) = TableTape.publish xs := rfl

/-- The table is available for the parent. The description remains a
writer until the root, so no node needs to copy a child description. -/
structure Node (b : ℕ) where
  rows : TableTape.Store b
  script : Writer
  gates : ℕ
  visits : ℕ

def finishNode (gates visits extra bits control : ℕ) (gs : Tally (Batch b)) (head : Writer)
    (a : Tally (TableTape.Store b)) : Tally (Node b) :=
  let g := gs.value.out
  let data := before head (before (closeFrame g.raw) (closeFrame g.actions))
  ⟨⟨a.value,data,gates+a.gates,visits+gs.value.visits⟩,
    extra+gs.gates,bits+gs.traffic+a.traffic,control+gs.control+a.control⟩

def node (gates visits extra bits control : ℕ) (gs : Tally (Batch b)) (head : Writer) :=
  finishNode gates visits extra bits control gs head (drainStack gs.value.out.stack)

def reference (z : Tally (Compiled b w n m)) : Tally (Node b) :=
  ⟨⟨z.value.rows,literal (tape z.value.data),z.value.gates,z.value.visits⟩,
    z.gates,z.traffic,z.control⟩

theorem node_eq {gates visits extra bits control : ℕ} {gs : Tally (BranchGroup b (List α))}
    {p : Codec α} {head : Writer} {make : List (Payload b) → List α → Script b w n m}
    (ok : ∀ xs ys, before head (literal ((series (payloadField b)).write xs ++
      (series p).write ys)) = literal (tape (make xs ys))) :
    node gates visits extra bits control (view p gs) head =
      reference (Forest.close gates visits extra bits control gs make) := by
  simp only [node,finishNode,view,block,drainStack_eq,close_frame]
  rw [before_literal,ok] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.drainStack_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.node_eq
