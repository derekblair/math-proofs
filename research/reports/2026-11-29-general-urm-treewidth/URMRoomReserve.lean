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

/-- Charge the initial solve and one conditioned solve per
edge. The larger probe allowance already includes its reserve. -/
theorem batch_le (B n g : ℕ) (s : Dense.Streams m) :
    (m+1)*sessionLimit n g s ≤ Ribbon.price B n g s := by
  have first := interior_le n m s.steps
  have later : limit n m s.steps+Span.extra n m s.steps ≤ probeReserve n m s.steps :=
    first.trans (Nat.le_add_right _ _)
  have allProbes := Nat.mul_le_mul_left m later
  cases bad : (HeadTape.screen g s.input false).1 with
  | true => simp [sessionLimit,bad]
  | false =>
    simp only [sessionLimit,Ribbon.price,bad,Bool.false_eq_true,if_false,Nat.succ_mul]
    omega

/-- Sum the retained snapshots even across different solves of
the same named session. No reclamation between calls is used. -/
theorem keep_all_le (B n g : ℕ) (s : Dense.Streams m) :
    (s.steps+2)*((m+1)*sessionLimit n g s) ≤ (Ribbon.price B n g s)^2 := by
  cases bad : (HeadTape.screen g s.input false).1 with
  | true => simp [sessionLimit,bad]
  | false =>
    have steps : s.steps+2 ≤ sessionLimit n g s := by
      simp only [sessionLimit,bad,Bool.false_eq_true,if_false,limit]
      omega
    rw [pow_two]
    exact Nat.mul_le_mul (steps.trans (session_le B n g s)) (batch_le B n g s)

/-- Retaining every sampled block, terminal and release across
one solve fits the square of the price of the named session. -/
theorem keep_le (B n g : ℕ) (s : Dense.Streams m) :
    (s.steps+2)*sessionLimit n g s ≤ (Ribbon.price B n g s)^2 := by
  have more : sessionLimit n g s ≤ (m+1)*sessionLimit n g s :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  exact (Nat.mul_le_mul_left (s.steps+2) more).trans (keep_all_le B n g s)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.limit_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.interior_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.session_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.batch_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.keep_all_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.keep_le
