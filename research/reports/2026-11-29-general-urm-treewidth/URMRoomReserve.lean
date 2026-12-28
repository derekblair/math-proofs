import URMRoomSession

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open Routing
variable {m : ℕ}

/-- Space at both boundaries fits in the previous allocation.
The comparison uses the read and write counts and does not add
a time charge for an occupied cell. -/
theorem limit_le (n m r : ℕ) :
    bound n m (bankSize n m) (r*cellBits n m)+cellBits n m ≤ limit n m r ∧
      limit n m r ≤ reserve n m r := by
  have c := cell_ge n m
  have a : bankSize n m ≤ (3*r+1)*bankSize n m :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  simp only [limit,bound,reserve,readCost,writeCost,Nat.succ_mul] at a ⊢
  constructor <;> omega

/-- The enlarged peak allowance for reader and selector heads
still fits the same time reserve, including at zero blocks. -/
theorem interior_le (n m r : ℕ) :
    limit n m r+Span.extra n m r ≤ reserve n m r := by
  have c := cell_ge n m
  have a : bankSize n m ≤ (3*r+1)*bankSize n m :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  simp only [limit,bound,Span.extra,blockBits,pinBits,Span.bank,Span.regs,
    reserve,readCost,writeCost,Nat.succ_mul] at a ⊢
  omega

def sessionLimit (n g : ℕ) (s : Dense.Streams m) :=
  if (HeadTape.screen g s.input false).1 then 0 else limit n m s.steps+Span.extra n m s.steps

theorem session_le (B n g : ℕ) (s : Dense.Streams m) :
    sessionLimit n g s ≤ Ribbon.price B n g s := by
  have h := interior_le n m s.steps
  cases bad : (HeadTape.screen g s.input false).1 <;>
    simp only [sessionLimit,Ribbon.price,bad,Bool.false_eq_true,if_true,if_false] <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.limit_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.interior_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.session_le
