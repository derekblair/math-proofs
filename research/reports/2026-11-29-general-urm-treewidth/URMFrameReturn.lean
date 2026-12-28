import URMFrameChild

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits
variable {b : ℕ} {α : Type}

/-- The outward pass leaves the client's accumulator alone. The
return pass uses the actual output tape, suffix and capacity. -/
def roundTrip (step : List Bool → α → α) (bs xs : List Bool) (a : α) : Pass α :=
  let y := turn (fun _ v => v) bs xs [false] a 0
  turn step y.slots y.tape (false::y.rest) y.value y.cost

theorem single (step : List Bool → α → α) (us : List (Program.State b))
    (good : ∀ u ∈ us, Good u) (tail s : List Bool) (a : α) (p : ℕ) :
    turn step (marks b) (TableTape.pack us ++ tail) (false::s) a p =
      ⟨us.reverse.foldr (fun u => step (encodeKey u)) a,marks b,
        TableTape.pack us.reverse ++ s,tail,p+rawCost us⟩ := by
  have h := turn_eq step us good [] tail s a p
  rw [List.append_nil] at h
  exact h

theorem idle (us : List (Program.State b)) (a : α) :
    us.foldr (fun _ v => v) a = a := by
  induction us with
  | nil => rfl
  | cons u us ih => exact ih

theorem roundTrip_eq (step : List Bool → α → α) (us : List (Program.State b))
    (good : ∀ u ∈ us, Good u) (tail : List Bool) (a : α) :
    roundTrip step (marks b) (TableTape.pack us ++ tail) a =
      ⟨us.foldr (fun u => step (encodeKey u)) a,marks b,TableTape.pack us ++ tail,[],
        Child.twice payment us⟩ := by
  have h := single (fun _ v => v) us good tail [] a 0
  rw [idle,zero_add] at h
  have g := single step us.reverse (fun u hu => good u (List.mem_reverse.mp hu))
    [] tail a (rawCost us)
  rw [List.reverse_reverse] at g
  rw [roundTrip,h]
  change turn step (marks b) (TableTape.pack us.reverse ++ []) (false::tail) a (rawCost us) = _
  rw [g]
  simp only [rawCost,Child.reverse_sum,Child.twice,two_mul]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.single
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.idle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.roundTrip_eq
