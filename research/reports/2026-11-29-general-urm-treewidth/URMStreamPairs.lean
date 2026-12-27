import URMStreamBlock

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open Linker.Template Linker.Producer
variable {b : ℕ} {α : Type}

/-- The right store is part of the accumulator of the left pass.
A new left row has access only to the store returned at the previous
iteration, including when that store encodes the empty table. -/
def pairStep (f : State b → State b → Tally (Batch b)) (u : State b)
    (z : Tally (Batch b) × TableTape.Store b) : Tally (Batch b) × TableTape.Store b :=
  let y := keepGroups z.2 (f u)
  (group y.1 z.1,y.2)

theorem pairStep_fold (xs : List (State b)) (s : TableTape.Store b)
    (f : State b → State b → Tally (Batch b)) :
    xs.foldr (pairStep f) (start b,s) =
      (xs.foldr (fun u => group (scanGroups s (f u))) (start b),s) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldr_cons,ih,List.foldr_cons]
    simp only [pairStep,keepGroups_store,scanGroups]

def scanBoth (left right : TableTape.Store b)
    (f : State b → State b → Tally (Batch b)) : Tally (Batch b) :=
  let r := TableTape.rewind (pairStep f) (start b,right) left.val left.property
  TableTape.extra r.traffic r.control r.value.1.1

theorem scanBoth_eq (left right : TableTape.Store b)
    (f : State b → State b → Tally (Batch b)) :
    scanBoth left right f = scanGroups left (fun u => scanGroups right (f u)) := by
  obtain ⟨xs,tail,eq⟩ := left.property
  have pair := TableTape.rewind_eq (pairStep f) (start b,right) xs tail
    left.val left.property eq
  have single := TableTape.rewind_eq (fun u => group (scanGroups right (f u))) (start b)
    xs tail left.val left.property eq
  unfold scanBoth
  rw [pair,pairStep_fold]
  exact congrArg (fun r : Tally (Tally (Batch b) × List Bool) =>
    TableTape.extra r.traffic r.control r.value.1) single.symm

/-- Exact prices for the actual nested writer fold, with zero right
passes on an empty left table and two stop reads per empty right scan. -/
theorem scanBoth_price (p : Codec α) (xs ys : List (State b))
    (f : State b → State b → Tally (BranchGroup b (List α))) :
    scanBoth (TableTape.packed xs) (TableTape.packed ys) (fun u v => view p (f u v)) =
      view (series (series p))
        (TableTape.extra (4*(TableTape.pack xs).length + xs.length * (4*(TableTape.pack ys).length))
          (2*TableTape.checks xs + xs.length * (2*TableTape.checks ys))
          (batches xs fun u => batches ys (f u))) := by
  simp only [scanBoth_eq,scanGroups_eq,TableTape.readStore_pair]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.pairStep_fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.scanBoth_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.scanBoth_price
