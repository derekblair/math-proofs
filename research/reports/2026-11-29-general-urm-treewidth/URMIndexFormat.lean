import URMJobPairs
import URMTableProbe
import URMTableBuffer
import URMCodePacket

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker Selector Sequential
variable {w h n m : ℕ}

/-- A table has its own stop. The payload of every row contains a
marked key with a separate stop, then an unmarked fixed operand.
No key dimension is computed during insertion. -/
def tape : Entries w h n m → List Bool → List Bool
  | [], tail => false::tail
  | (k,x)::xs, tail => true::Spool.cells k (false::(record (argLayout w h n m) x ++ tape xs tail))

def label (k : List Bool) := true::Spool.cells k [false]

def row (k : List Bool) (x : Operand w h n m) :=
  label k ++ record (argLayout w h n m) x

theorem cells_tail (k tail : List Bool) :
    Spool.cells k [false] ++ tail = Spool.cells k (false::tail) := by
  induction k <;> simp_all only [Spool.cells,List.cons_append,List.nil_append]

theorem tape_cons (k : List Bool) (x : Operand w h n m) (xs : Entries w h n m)
    (tail : List Bool) :
    tape ((k,x)::xs) tail = row k x ++ tape xs tail := by
  simp only [tape,row,label,List.append_assoc,List.cons_append,cells_tail]

theorem label_length (k : List Bool) : (label k).length = 2*k.length+2 := by
  unfold label
  induction k with
  | nil => rfl
  | cons x xs ih =>
    simp only [Spool.cells,List.length_cons] at ih ⊢
    omega

theorem word_length (x : Operand w h n m) :
    (record (argLayout w h n m) x).length = argWidth w h n m := by
  simp only [record,List.length_ofFn]

theorem row_length (k : List Bool) (x : Operand w h n m) :
    (row k x).length = 2*k.length+2+argWidth w h n m := by
  rw [row,List.length_append,label_length,word_length]

theorem fetch_le (w h n m : ℕ) (xs : List Bool) :
    (Sequential.fetch (argLayout w h n m) xs).rest.length ≤ xs.length :=
  CodeGen.pull_shorter _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.cells_tail
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.tape_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.label_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.word_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.row_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.fetch_le
