import URMForestAcross

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open Linker.Producer
variable {b : ℕ} {α : Type}

/-- A table scan adds no gates. Only the transfers and tag tests
change, and these are independent of the action on each row. -/
def extra (bits tests : ℕ) (z : Tally α) : Tally α :=
  ⟨z.value,z.gates,bits+z.traffic,tests+z.control⟩

theorem extra_per_row (xs : List (State b)) (step : State b → Tally (BranchGroup b α))
    (bits tests : ℕ) :
    batches xs (fun x => extra bits tests (step x)) =
      extra (xs.length * bits) (xs.length * tests) (batches xs step) := by
  have cons (f : State b → Tally (BranchGroup b α)) (x : State b) (ys : List (State b)) :
      batches (x::ys) f = prependBatch f x (batches ys f) := by
    simp only [batches,prependBatch,List.map_cons,List.flatMap_cons,List.sum_cons]
  induction xs with
  | nil => simp [batches,extra]
  | cons x xs ih =>
    rw [cons,ih,cons step x xs]
    simp only [prependBatch,extra,List.length_cons,Nat.succ_mul]
    congr 1 <;> omega

def roundTrip (us : List (State b)) := (pack us).length + (pack us).length

theorem one_scan (xs : List (State b)) (step : State b → Tally (BranchGroup b α)) :
    scanBatches xs step = extra (roundTrip xs) (checks xs) (batches xs step) :=
  scanBatches_eq xs step

/-- Exact cost for the two nested table folds before bounding either
length. An empty left table incurs no right scan. For an empty right
table there is still one right stop per left row. -/
theorem pair_scan (xs ys : List (State b)) (step : State b → State b → Tally (BranchGroup b α)) :
    (scanBatches xs fun x => scanBatches ys (step x)) =
      extra (roundTrip xs + xs.length * roundTrip ys)
        (checks xs + xs.length * checks ys)
        (batches xs fun x => batches ys (step x)) := by
  simp only [one_scan]
  rw [extra_per_row xs (fun x => batches ys (step x)) (roundTrip ys) (checks ys)]
  simp only [extra,Nat.add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.extra_per_row
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.one_scan
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.pair_scan
