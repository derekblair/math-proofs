import URMFrameDepth

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest KeyBits

/-- Both capacity-dependent loops receive marks. There is no
binary width parameter or arithmetic on a measured stack length. -/
def capacityTapes (bs : List Bool) : Pair :=
  let s := prepare bs
  let d := reduceWord s.fuel s.word [] s.cost
  ⟨s.slots,d.1,d.2⟩

def initPrice (b : ℕ) := (capacityTapes (marks b)).cost

theorem capacity_eq (b : ℕ) :
    capacityTapes (marks b) = ⟨marks b,marks (depth b),initPrice b⟩ := by
  have h := (reduceWord_spec (7*b+1) (7*b+1) 0 (33*b+7) le_rfl).1
  rw [zero_add,digitsNeeded,if_neg (Nat.succ_ne_zero _)] at h
  change (reduceWord (marks (7*b+1)) (tag (7*b+1) []) [] (33*b+7)).1 = marks (depth b) at h
  simp only [initPrice,capacityTapes,prepare_eq,h]

theorem initPrice_le (b : ℕ) :
    initPrice b ≤ 33*b+7+(7*b+1)*(5*(7*b+1)+16)+4 := by
  rw [initPrice,capacityTapes,prepare_eq]
  exact (reduceWord_spec (7*b+1) (7*b+1) 0 (33*b+7) le_rfl).2

theorem dims_le (b : ℕ) :
    b ≤ keyWidth b ∧ 7*b+1 ≤ keyWidth b ∧ depth b ≤ keyWidth b := by
  have h := Nat.log_le_self 2 (7*b+1)
  unfold depth keyWidth
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.capacity_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.initPrice_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.dims_le
