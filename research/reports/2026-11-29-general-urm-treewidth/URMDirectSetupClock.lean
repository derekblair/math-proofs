import URMFeedPair
import URMForkStepSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup
open Returns (Head)
open Sequential.Serial.Ribbon

/-- The vertex count is supplied in little-endian binary on a
separate head. Even zero occupies one cell. -/
def word (q : ℕ) : Head := ⟨List.ofFn (digits (Nat.log 2 q+1) q),[]⟩

theorem word_value (q : ℕ) :
    number (Nat.log 2 q+1) (Sequential.pull (Nat.log 2 q+1) (Setup.word q).live).value = q := by
  have h := Sequential.pull_spec (Nat.log 2 q+1) (digits (Nat.log 2 q+1) q) []
  rw [List.append_nil] at h
  simp only [Setup.word,h]
  exact number_digits _ _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q)

/-- The fork does not inspect a numerical width. It preserves the
word and creates one mark per bit for the endpoint shuttles. -/
theorem endpoint (q : ℕ) :
    let z := CodeGen.Emit.Feed.clock (Setup.word q)
    z.kept = Setup.word q ∧ z.made.live = Sequential.Serial.Memory.Frame.marks (Nat.log 2 q+1) ∧
      z.work = 18*(Nat.log 2 q+1)+3 := by
  simpa only [Setup.word,List.length_ofFn] using CodeGen.Emit.Feed.clock_eq (Setup.word q)

def clockSpace (w : Head) (i : ℕ) :=
  Spindle.ForkStep.size (Spindle.ForkStep.after .one i (Spindle.ForkStep.start w [] [] []))

/-- Include the source, generated clock and both reversal tapes.
All four are still allocated at the final elementary transition. -/
theorem clock_peak (q : ℕ) :
    (∀ i, clockSpace (Setup.word q) i ≤ 4*(Nat.log 2 q+1)) ∧
      clockSpace (Setup.word q) (8*(Nat.log 2 q+1)+3) = 4*(Nat.log 2 q+1) := by
  have width : (Setup.word q).live.length = Nat.log 2 q+1 := by
    simp only [Setup.word,List.length_ofFn]
  have cap : Spindle.ForkStep.capacity (Setup.word q) [] [] [] = 4*(Nat.log 2 q+1) := by
    simp only [Spindle.ForkStep.capacity,Spindle.cells,Setup.word,List.length_nil,List.length_ofFn]
    omega
  simpa only [clockSpace,Spindle.ForkStep.gates,add_zero,width,cap] using
    Spindle.ForkStep.room .one (Setup.word q) [] [] []

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.word_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.endpoint
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.clock_peak
