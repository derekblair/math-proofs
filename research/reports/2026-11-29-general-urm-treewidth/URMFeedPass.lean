import URMFrameReturn
import URMFeedLoad

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Feeder
open Stream.Returns (Head putBit)
open Sequential.Serial.Memory
open KeyBits
variable {b : ℕ} {α : Type}

/-- Put the continuation bit back on the deposited key, leaving
the independent copy that rebuilds the table to the frame reader. -/
def stamp (k : List Bool) : Head := putBit true ⟨k,[]⟩

theorem stamp_eq (u : State b) : stamp (encodeKey u) = marked u [] [] := by
  simp only [marked,List.append_nil] <;> rfl

/-- Charge the marker writes at each actual invocation on the return
pass. The grouped client accounts for its own work in its accumulator. -/
def metered (q : ℕ) (step : List Bool → α → α) (bs xs : List Bool) (a : α) : Frame.Pass α :=
  let z := Frame.roundTrip (fun k (t : α × ℕ) => (step k t.1,t.2+q)) bs xs (a,0)
  ⟨z.value.1,z.slots,z.tape,z.rest,z.cost+z.value.2⟩

theorem metered_eq (q : ℕ) (step : List Bool → α → α) (us : List (State b))
    (good : ∀ u ∈ us, Good u) (tail : List Bool) (a : α) :
    metered q step (Frame.marks b) (TableTape.pack us ++ tail) a =
      ⟨us.foldr (fun u => step (encodeKey u)) a,Frame.marks b,TableTape.pack us ++ tail,[],
        TableTape.Child.twice Frame.payment us+q*us.length⟩ := by
  have fold (ws : List (State b)) :
      ws.foldr (fun u (t : α × ℕ) => (step (encodeKey u) t.1,t.2+q)) (a,0) =
        (ws.foldr (fun u => step (encodeKey u)) a,q*ws.length) := by
    induction ws with
    | nil => simp
    | cons u ws ih => simp only [List.foldr_cons,ih,List.length_cons,Nat.mul_succ]
  have trip := Frame.roundTrip_eq (fun k (t : α × ℕ) => (step k t.1,t.2+q))
    us good tail (a,0)
  simp only [metered,trip,fold]

def unary (step : Head → α → α) (bs xs : List Bool) (a : α) : Frame.Pass α :=
  metered 2 (fun k => step (stamp k)) bs xs a

def unaryCost (us : List (State b)) := TableTape.Child.twice Frame.payment us+2*us.length

theorem unary_eq (step : Head → α → α) (us : List (State b))
    (good : ∀ u ∈ us, Good u) (tail : List Bool) (a : α) :
    unary step (Frame.marks b) (TableTape.pack us ++ tail) a =
      ⟨us.foldr (fun u => step (marked u [] [])) a,Frame.marks b,
        TableTape.pack us ++ tail,[],unaryCost us⟩ := by
  have trip := metered_eq 2 (fun k => step (stamp k)) us good tail a
  simp only [unary,trip,stamp_eq,unaryCost]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Feeder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Feeder.stamp_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Feeder.metered_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Feeder.unary_eq
