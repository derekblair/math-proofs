import URMSerialSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Dense Linker
variable {m : ℕ} {α : Type}

/-- The extra charges are in the successful branch only. The
unmodified guard still emits the same disabled answer on rejection. -/
def invoice (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α) :=
  Pulse.sessionBill x n g s k (marker+extra n m s.steps move+m*bankExtra n m) select

theorem reject (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α)
    (bad : (HeadTape.screen g s.input false).1 = true) :
    invoice x n g s k marker move select =
      Pulse.sessionBill x n g s k marker select := by
  simp only [invoice,Pulse.sessionBill,Pulse.session_eq,bad,if_true]

theorem accept (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α)
    (ok : (HeadTape.screen g s.input false).1 = false) :
    invoice x n g s k marker move select =
      Pulse.sessionBill x n g s k marker select+extra n m s.steps move+m*bankExtra n m := by
  simp only [invoice,Pulse.sessionBill,Pulse.session_eq,ok,Bool.false_eq_true,if_false]
  omega

theorem invoice_le (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α)
    (h : extra n m s.steps move ≤ 15*(select (Pulse.walkBits n g s k)).out.gates) :
    invoice x n g s k marker move select ≤ 16*Pulse.sessionBill x n g s k marker select := by
  cases e : (HeadTape.screen g s.input false).1 with
  | true =>
    rw [reject x n g s k marker move select e]
    omega
  | false =>
    have banks := all_banks_le n g s
    rw [accept x n g s k marker move select e]
    simp only [Pulse.sessionBill,Pulse.session_eq,e,Bool.false_eq_true,if_false,
      Allocation.cost,Producer.walkBill,Linker.bill]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.reject
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.accept
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.invoice_le
