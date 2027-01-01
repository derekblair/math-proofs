import URMPeakFrame

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Sequential.Serial.Memory
open KeyBits
variable {b : ℕ}

/-- On the outward pass the client is idle. On the return pass
use the slots, reversed tape and suffix produced by Frame.turn. -/
def tripCut (park : ℕ) (client : List Bool → ℕ) (bs xs : List Bool) :=
  let y := Frame.turn (fun _ a => a) bs xs [false] () 0
  max (passCut park (fun _ => park) bs xs [false])
    (passCut park client y.slots y.tape (false::y.rest))

def frameLimit (b len : ℕ) := len+1+2*b+copyLimit b

theorem tripCut_le (park r : ℕ) (client : List Bool → ℕ) (us : List (Program.State b))
    (good : ∀ u ∈ us, Good u) (parked : park ≤ r)
    (visit : ∀ u ∈ us, client (encodeKey u) ≤ r) (xs : List Bool) :
    tripCut park client (Frame.marks b) (TableTape.pack us ++ xs) ≤
      frameLimit b (TableTape.pack us ++ xs).length + r := by
  have out := passCut_le park r (fun _ => park) us good parked (fun _ _ => parked) xs [false]
  have back := passCut_le park r client us.reverse
    (fun u h => good u (List.mem_reverse.mp h)) parked
    (fun u h => visit u (List.mem_reverse.mp h)) [] (false::xs)
  have eq := Frame.single (fun _ a => a) us good xs [] () 0
  simp only [tripCut,eq,frameLimit,List.length_append,List.length_nil,List.length_cons,
    (TableTape.reverse_prices us).1] at out back ⊢
  exact max_le (by omega) (by omega)

theorem frameLimit_live (us : List (Program.State b)) (xs : List Bool) :
    (Frame.marks b).length+(TableTape.pack us ++ xs).length ≤
      frameLimit b (TableTape.pack us ++ xs).length := by
  simp only [frameLimit,Frame.marks,List.length_replicate]
  omega

def tableLimit (b : ℕ) := frameLimit b (1+states b*(keyWidth b+1))

theorem frameLimit_le (us : List (Program.State b)) (good : ∀ u ∈ us, Good u)
    (len : us.length ≤ states b) (xs : List Bool) :
    frameLimit b (TableTape.pack us ++ xs).length ≤ tableLimit b+xs.length := by
  have h := (TableTape.lengths us good).1
  have count := Nat.mul_le_mul_right (keyWidth b+1) len
  simp only [tableLimit,frameLimit,List.length_append]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.tripCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.frameLimit_live
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.frameLimit_le
