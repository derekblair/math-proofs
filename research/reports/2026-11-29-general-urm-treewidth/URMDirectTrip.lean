import URMDirectBack

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open TableTape Sequential.Serial.Memory
variable {b : ℕ} {α : Type} {us : List (State b)}

abbrev Clock (b : ℕ) := {s : List Bool // s = Sequential.Serial.Memory.Frame.marks b}

def outward (c : Clock b) (s : Source us) :=
  Frame.turn (fun _ v => v) c.val s.val.val [false] () 0

theorem outward_eq (c : Clock b) (s : Source us) (good : ∀ u ∈ us, Good u) :
    outward c s = ⟨(),Sequential.Serial.Memory.Frame.marks b,TableTape.pack us.reverse ++ [],[],Frame.rawCost us⟩ := by
  have h := Frame.single (fun _ v => v) us good [] [] () 0
  rw [Frame.idle,zero_add] at h
  rw [outward,c.property,source_eq s]
  exact h

theorem valid (c : Clock b) (s : Source us) (good : ∀ u ∈ us, Good u) :
    (outward c s).slots = Sequential.Serial.Memory.Frame.marks b ∧ Child.Valid b (outward c s).tape := by
  rw [outward_eq c s good]
  exact ⟨rfl,us.reverse,[],rfl,fun u hu => good u (List.mem_reverse.mp hu)⟩

def trip (c : Clock b) (s : Source us) (good : ∀ u ∈ us, Good u)
    (step : Key b → α → α) (z : α) :=
  let y := outward c s
  let h := valid c s good
  returning step y.slots y.tape h.1 h.2 (false::y.rest) z y.cost

theorem trip_eq (c : Clock b) (s : Source us) (good : ∀ u ∈ us, Good u)
    (step : Key b → α → α) (spec : State b → α → α)
    (same : ∀ k, step k = spec (row k)) (z : α) :
    trip c s good step z =
      ⟨us.foldr spec z,c.val,s.val.val,[],Child.twice Frame.payment us⟩ := by
  let y := outward c s
  have h := valid c s good
  have e := outward_eq c s good
  have eq : y.tape = TableTape.pack us.reverse ++ [] := congrArg Frame.Pass.tape e
  have r := returning_eq step spec same us.reverse [] y.slots y.tape h.1 h.2 eq
    (fun u hu => good u (List.mem_reverse.mp hu)) [] y.rest z y.cost
  change trip c s good step z = Frame.Pass.mk _ _ _ _ _ at r
  rw [r]
  simp only [y,e,c.property,source_eq s,List.reverse_reverse,List.append_nil,Frame.rawCost,
    Child.reverse_sum,Child.twice,two_mul]

/-- The specification is used only in proof fields. Reuse the actual
clock and tape returned by the second pass. -/
def repeatable (c : Clock b) (s : Source us) (good : ∀ u ∈ us, Good u)
    (step : Key b → α → α) (spec : State b → α → α)
    (same : ∀ k, step k = spec (row k)) (z : α) : (α × ℕ) × Clock b × Source us :=
  let y := trip c s good step z
  have e := trip_eq c s good step spec same z
  ((y.value,y.cost),⟨y.slots,(congrArg Frame.Pass.slots e).trans c.property⟩,
    keepSource y.tape ((congrArg Frame.Pass.tape e).trans (congrArg Subtype.val s.property)))

theorem repeatable_eq (c : Clock b) (s : Source us) (good : ∀ u ∈ us, Good u)
    (step : Key b → α → α) (spec : State b → α → α)
    (same : ∀ k, step k = spec (row k)) (z : α) :
    repeatable c s good step spec same z =
      ((us.foldr spec z,Child.twice Frame.payment us),c,s) := by
  have e := trip_eq c s good step spec same z
  exact Prod.ext (Prod.ext (congrArg Frame.Pass.value e) (congrArg Frame.Pass.cost e))
    (Prod.ext (Subtype.ext (congrArg Frame.Pass.slots e))
      (Subtype.ext (Subtype.ext (congrArg Frame.Pass.tape e))))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.outward_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.valid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.trip_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.repeatable_eq
