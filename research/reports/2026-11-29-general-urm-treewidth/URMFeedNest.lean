import URMFeedPass

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Feeder
open Stream.Returns (Head)
open Sequential.Serial.Memory
open KeyBits
variable {b : ℕ} {α : Type}

structure Joined (α : Type) where
  value : α
  leftSlots : List Bool
  rightSlots : List Bool
  left : List Bool
  right : List Bool
  cost : ℕ

/-- Keep the left key during a full round trip on the current right
tape. Both marker writes occur inside the grouped pair callback.
Forward the returned tape and slots, adding the new scan to the bill. -/
def innerPass (step : Head → Head → α → α) (k : List Bool) (t : Frame.Pass α) : Frame.Pass α :=
  let y := metered 4 (fun l => step (stamp k) (stamp l)) t.slots t.tape t.value
  { y with cost := t.cost+y.cost }

def nest (step : Head → Head → α → α) (bs cs xs ys : List Bool) (a : α) : Joined α :=
  let y := Frame.roundTrip (innerPass step) bs xs ⟨a,cs,ys,[],0⟩
  ⟨y.value.value,y.slots,y.value.slots,y.tape,y.value.tape,y.cost+y.value.cost⟩

def nestCost (us vs : List (State b)) :=
  TableTape.Child.twice Frame.payment us+
    us.length*(TableTape.Child.twice Frame.payment vs+4*vs.length)

/-- An empty left table issues no inner scans. If only the right table
is empty, every inner scan completes without a pair callback. -/
theorem inner_fold (step : Head → Head → α → α) (us vs : List (State b))
    (hv : ∀ v ∈ vs, Good v) (ys : List Bool) (a : α) :
    us.foldr (fun u => innerPass step (encodeKey u))
        ⟨a,Frame.marks b,TableTape.pack vs ++ ys,[],0⟩ =
      ⟨us.foldr (fun u z => vs.foldr (fun v => step (marked u [] []) (marked v [] [])) z) a,
        Frame.marks b,TableTape.pack vs ++ ys,[],
        us.length*(TableTape.Child.twice Frame.payment vs+4*vs.length)⟩ := by
  induction us with
  | nil => simp only [List.foldr_nil,List.length_nil,zero_mul]
  | cons u us ih =>
    rw [List.foldr_cons,ih]
    have trip := metered_eq 4 (fun l => step (marked u [] []) (stamp l)) vs hv ys
    simp only [innerPass,trip,stamp_eq,List.foldr_cons,
      List.length_cons,Nat.succ_mul]

theorem nest_eq (step : Head → Head → α → α) (us vs : List (State b))
    (hu : ∀ u ∈ us, Good u) (hv : ∀ v ∈ vs, Good v) (xs ys : List Bool) (a : α) :
    nest step (Frame.marks b) (Frame.marks b)
        (TableTape.pack us ++ xs) (TableTape.pack vs ++ ys) a =
      ⟨us.foldr (fun u z => vs.foldr (fun v => step (marked u [] []) (marked v [] [])) z) a,
        Frame.marks b,Frame.marks b,TableTape.pack us ++ xs,TableTape.pack vs ++ ys,
        nestCost us vs⟩ := by
  have trip := Frame.roundTrip_eq (innerPass step) us hu xs
    ⟨a,Frame.marks b,TableTape.pack vs ++ ys,[],0⟩
  simp only [nest,trip,inner_fold step us vs hv ys a,nestCost]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Feeder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Feeder.inner_fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Feeder.nest_eq
