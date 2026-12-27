import URMStreamTree
import URMTableChildPrice
import URMStreamChildPairs

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open Linker.Producer
variable {b k : ℕ}

/-- Only the output tape carries a prefix proof. The stack writer
and the word reader both run on bits. -/
def forgetPrefix (a : Tally (TableTape.Store b)) : Tally (List Bool) :=
  ⟨a.value.val,a.gates,a.traffic,a.control⟩

theorem rawStack_eq (m : ℕ) (t : Tree b) (x : Stack b) (h : x = stacked (rawStates m t)) :
    TableTape.Raw.stack b (x.val [false]) =
      ⟨⟨forgetPrefix (drainStack x),TableTape.nodeWidth m t⟩,
        TableTape.Raw.nodeCost m t,TableTape.Raw.nodeTests m t⟩ := by
  subst x
  exact TableTape.Raw.stack_raw m t

def collectionGates (m : ℕ) (t : Tree b) :=
  TableTape.Raw.nodeCost m t + TableTape.nodeWidth m t

def readerGates (m : ℕ) (t : Tree b) :=
  TableTape.Child.nodeGates m t + collectionGates m t

/-- Reattach the prefix proof without running the reference reader. -/
def asStore (z : TableTape.Raw.Meter TableTape.WordRun)
    (h : TableTape.Prefix b z.value.value.value) : TableTape.Raw.Meter (Tally (TableTape.Store b)) :=
  let a := z.value.value
  ⟨⟨⟨a.value,h⟩,a.gates,a.traffic,a.control⟩,z.gates+z.value.gates,z.tests⟩

theorem asStore_eq (a : Tally (TableTape.Store b)) (g r c : ℕ)
    (z : TableTape.Raw.Meter TableTape.WordRun) (h : TableTape.Prefix b z.value.value.value)
    (eq : z = ⟨⟨forgetPrefix a,g⟩,r,c⟩) : asStore z h = ⟨a,r+g,c⟩ := by
  subst z
  rfl

/-- Keep the extra gates and decisions separate from the old tally. -/
abbrev Priced {α : Type} (a : α) (g c : ℕ) :=
  {z : TableTape.Raw.Meter α // z = ⟨a,g,c⟩}

def wordDrainStack (m : ℕ) (t : Tree b) (x : Stack b) (h : x = stacked (rawStates m t)) :
    Priced (drainStack x) (collectionGates m t) (TableTape.Raw.nodeTests m t) :=
  let z := TableTape.Raw.stack b (x.val [false])
  let eq := rawStack_eq m t x h
  let ok : TableTape.Prefix b z.value.value.value := by
    change TableTape.Prefix b (TableTape.Raw.stack b (x.val [false])).value.value.value
    rw [eq]
    exact (drainStack x).value.property
  ⟨asStore z ok,asStore_eq _ _ _ _ z ok eq⟩

def wordNode (m : ℕ) (t : Tree b) (prev tests gates visits extra bits control : ℕ)
    (gs : Tally (Batch b)) (head : Writer) (raw : gs.value.out.stack = stacked (rawStates m t)) :
    Priced (node gates visits extra bits control gs head) (prev+collectionGates m t)
      (tests+TableTape.Raw.nodeTests m t) :=
  let a := wordDrainStack m t gs.value.out.stack raw
  ⟨⟨finishNode gates visits extra bits control gs head a.val.value,prev+a.val.gates,
      tests+a.val.tests⟩,
    by rw [a.property] <;> rfl⟩

theorem produce_rows (n m : ℕ) (o : Outline b k) :
    (produce n m o).value.rows = TableTape.packed (keys m (openTree o)) := by
  simp only [produce_eq,reference,build_eq,storedResult,groups_spec]

def childSource (n m : ℕ) (o : Outline b k) {g c : ℕ} (p : Priced (produce n m o) g c) :
    Source (keys m (openTree o)) :=
  ⟨p.val.value.value.rows,by rw [p.property]; exact produce_rows n m o⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.rawStack_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.asStore_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.produce_rows
