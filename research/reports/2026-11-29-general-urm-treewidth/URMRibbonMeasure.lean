import URMRibbonWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks marks_succ spread rev_marks)
open KeyBits (tag)

/-- The second output has one mark per input bit regardless
of its value. Restore the first output in its original order. -/
def measure (xs : List Bool) := fork (fun _ _ => true) xs

theorem measure_eq (xs : List Bool) :
    measure xs = ⟨xs,marks xs.length,forkFee xs.length⟩ := by
  have h : image (fun _ _ => true) xs = marks xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [image,List.length_cons,marks_succ,ih]
  rw [measure,fork_eq,h]

theorem terminated (m : ℕ) : marks m ++ [false] = tag m [] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [marks_succ,List.cons_append,tag,ih]

/-- Preserve the edge marks for later splits. The zero case
still needs one score position above the weight exponent. -/
def scoreMarks (bs ms : List Bool) : Memory.Frame.Pair :=
  let e := spread ms ⟨[],[],0⟩
  match e.first with
  | [] => ⟨true::bs,e.second,e.cost+3⟩
  | x::xs =>
    let a := spread (x::xs) ⟨[],[],e.cost+3⟩
    let v := HeadTape.restore a.second [false] a.cost
    let u := Memory.Frame.reduceWord a.first v.1 bs v.2
    ⟨u.1,e.second,u.2⟩

def scoreWork (B m : ℕ) := (scoreMarks (marks B) (marks m)).cost

theorem score_zero (B : ℕ) :
    scoreMarks (marks B) (marks 0) = ⟨marks (B+1),marks 0,4⟩ := by
  rw [marks_succ B] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.measure_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.terminated
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.score_zero
