import URMStreamTree
import URMTableWordPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open Linker.Producer
variable {b k : ℕ}

/-- Only the output tape carries a prefix proof. The stack writer
and the word reader both run on bits. -/
def forgetPrefix (a : Tally (TableTape.Store b)) : Tally (List Bool) :=
  ⟨a.value.val,a.gates,a.traffic,a.control⟩

theorem rawStack_eq (m : ℕ) (t : Tree b) (x : Stack b) (h : x = stacked (rawStates m t)) :
    TableTape.wordStack b (x.val [false]) =
      ⟨forgetPrefix (drainStack x),TableTape.nodeWidth m t⟩ := by
  subst x
  exact TableTape.wordStack_raw m t

/-- Reattach the prefix proof without running the reference reader. -/
def asStore (z : TableTape.WordRun) (h : TableTape.Prefix b z.value.value) :
    Output (Tally (TableTape.Store b)) :=
  ⟨⟨⟨z.value.value,h⟩,z.value.gates,z.value.traffic,z.value.control⟩,z.gates⟩

theorem asStore_eq (a : Tally (TableTape.Store b)) (g : ℕ)
    (z : TableTape.WordRun) (h : TableTape.Prefix b z.value.value)
    (eq : z = ⟨forgetPrefix a,g⟩) : asStore z h = ⟨a,g⟩ := by
  subst z
  rfl

/-- The two indices are specifications. The data are the result
of one pass with the width meter outside the previous counters. -/
abbrev Priced {α : Type} (a : α) (g : ℕ) := {z : Output α // z = ⟨a,g⟩}

def wordDrainStack (m : ℕ) (t : Tree b) (x : Stack b) (h : x = stacked (rawStates m t)) :
    Priced (drainStack x) (TableTape.nodeWidth m t) :=
  let z := TableTape.wordStack b (x.val [false])
  let eq := rawStack_eq m t x h
  let ok : TableTape.Prefix b z.value.value := by
    change TableTape.Prefix b (TableTape.wordStack b (x.val [false])).value.value
    rw [eq]
    exact (drainStack x).value.property
  ⟨asStore z ok,asStore_eq _ _ z ok eq⟩

def wordNode (m : ℕ) (t : Tree b) (prev gates visits extra bits control : ℕ)
    (gs : Tally (Batch b)) (head : Writer) (raw : gs.value.out.stack = stacked (rawStates m t)) :
    Priced (node gates visits extra bits control gs head) (prev+TableTape.nodeWidth m t) :=
  let a := wordDrainStack m t gs.value.out.stack raw
  ⟨⟨finishNode gates visits extra bits control gs head a.val.value,prev+a.val.gates⟩,
    by rw [a.property] <;> rfl⟩

theorem produce_rows (n m : ℕ) (o : Outline b k) :
    (produce n m o).value.rows = TableTape.packed (keys m (openTree o)) := by
  simp only [produce_eq,reference,build_eq,storedResult,groups_spec]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.rawStack_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.asStore_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.produce_rows
