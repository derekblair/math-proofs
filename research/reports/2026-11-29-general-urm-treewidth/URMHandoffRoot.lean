import URMHandoffFold
import URMIndexRoot

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector
variable {w h n m : ℕ}

structure Probe (w h n m : ℕ) where
  key : List Bool
  hit : Option (Operand w h n m)
  gates : ℕ
  cost : ℕ

def compareRow (v : Probe w h n m) (k : List Bool) (x : Operand w h n m) :
    Bool × Probe w h n m :=
  let t := IndexTape.inspectKey v.key k
  let yes := t.1.value.1
  (yes,⟨t.1.value.2,if yes then some x else none,v.gates+t.1.gates,v.cost+t.2⟩)

def answer (v : Probe w h n m) : Output (Operand w h n m) × ℕ :=
  match v.hit with
  | none => (⟨inactive w h n m,v.gates⟩,v.cost+1+IndexTape.dropCost v.key)
  | some x => (⟨x,v.gates⟩,v.cost+IndexTape.dropCost v.key)

theorem answer_eq (xs : Entries w h n m) (key : List Bool) (g c : ℕ) :
    answer (inspectRows compareRow xs ⟨key,none,g,c⟩) = IndexTape.locate xs key g c := by
  induction xs generalizing key g c with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨k,x⟩ := z
    by_cases hit : (IndexTape.inspectKey key k).1.value.1 = true
    · simp only [inspectRows,compareRow,if_pos hit,IndexTape.locate] <;> rfl
    · simp only [inspectRows,compareRow,if_neg hit,IndexTape.locate,ih]

/-- A hit finishes at the end of its operand. The unopened suffix
may be discarded as a whole. The ledger reserves a complete drain. -/
def findRoot (w h n m : ℕ) (key s : List Bool) : Output (Operand w h n m) × ℕ :=
  let a := TableTape.stageQuery key
  answer (visit compareRow s ⟨a.value,none,0,2*a.traffic+a.control⟩)

theorem findRoot_eq (w h n m : ℕ) (key s : List Bool) :
    findRoot w h n m key s = IndexTape.lookup key (IndexTape.drain w h n m s).rows := by
  simp only [findRoot,visit_eq,answer_eq,IndexTape.lookup]

theorem first_hit (key k : List Bool) (x : Operand w h n m) (tail : List Bool)
    (hit : (KeyBits.Canon.compareBits key k).value = true) :
    (findRoot w h n m key (IndexTape.row k x ++ tail)).1.value = x := by
  rw [IndexTape.row,List.append_assoc,IndexTape.label,List.cons_append,IndexTape.cells_tail]
  simp only [findRoot,TableTape.stageQuery_eq]
  rw [visit]
  simp only [pop_eq,compareRow,IndexTape.inspect_eq,if_pos hit] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.answer_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.findRoot_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.first_hit
