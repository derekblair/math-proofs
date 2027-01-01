import URMSerialUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Dense Linker
variable {m : ℕ} {α : Type}

/-- A size-only increment when the outside guard passes. -/
def increment (n m r move : ℕ) :=
  let d := m+1
  let s := n+1
  let k := d*d
  let C := 60*k*k+155*k+260*s+83
  let J := 10*(m*(2+s))+8*m+2
  let S := 70*s+14*d*d+48*d+24
  (m+1)*r*C+m*(J+S+move)

theorem increment_eq (n m r move : ℕ) :
    extra n m r move+m*bankExtra n m = increment n m r move := by
  simp only [extra,probeFee,fee_closed,scalar_closed,bankExtra,bankSize,width,increment]
  ring

theorem invoice_exact (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α) :
    invoice x n g s k marker move select =
      Pulse.sessionBill x n g s k marker select +
        (if (HeadTape.screen g s.input false).1 then 0 else increment n m s.steps move) := by
  cases e : (HeadTape.screen g s.input false).1 with
  | true => simp only [reject x n g s k marker move select e,if_true,add_zero]
  | false =>
    rw [accept x n g s k marker move select e,if_neg Bool.false_ne_true,
      ← increment_eq,add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.increment_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.invoice_exact
