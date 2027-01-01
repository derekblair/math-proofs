import URMTableStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Producer
variable {b : ℕ}

/-- Each probe reads a marked record and a paired query prefix
twice. Setup reads the whole query once. Discard reads it once
more on a hit, installation twice more on a miss plus the stop. -/
def probeReads (u : State b) : List (State b) → ℕ
  | [] => 3*(encodeKey u).length+1
  | v::vs =>
    let q := (encodeKey u).length
    let m := min q (encodeKey v).length
    2*((encodeKey v).length+1)+2*m + if (equalKey u v).value then 2*q else probeReads u vs

theorem place_balance (u : State b) (xs : List (State b)) :
    let z := place b (encodeKey u) (pack xs)
    z.traffic + (pack xs).length = 2*probeReads u xs + z.value.length := by
  induction xs with
  | nil =>
    simp only [pack,place_stop,probeReads,List.length_append,List.length_cons,List.length_nil]
    omega
  | cons v vs ih =>
    by_cases h : (equalKey u v).value = true
    · simp only [pack,place_row,probeReads,if_pos h,List.length_cons,List.length_append]
      omega
    · simp only [pack,place_row,probeReads,if_neg h,List.length_cons,List.length_append]
      omega

/-- Include the raw stack, beginning with its stop. The list of
representatives in the formula is only a specification. -/
def gatherReads : List (State b) → ℕ
  | [] => 1
  | u::us =>
    gatherReads us + ((encodeKey u).length+1) +
      probeReads (labelOf u) (distinctRows us).value

/-- All writes except those surviving in the final table pair
with reads. This includes the initial table stop even for no rows. -/
theorem gather_balance (xs : List (State b)) :
    (gatherTape xs).traffic = 2*gatherReads xs + (gatherTape xs).value.length := by
  induction xs with
  | nil => rw [gather_nil] <;> rfl
  | cons u us ih =>
    have h := place_balance (labelOf u) (distinctRows us).value
    rw [← (gather_eq us).1] at h
    simp only [gather_cons,gatherReads]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_balance
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.gather_balance
