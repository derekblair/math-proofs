import URMMillTotal
import URMDecisionInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)
open Dense Linker

variable {m : ℕ} {α : Type}

theorem all_plays_le (n m r move : ℕ) :
    (m+1)*r*coreCost n m ≤ 2*extra n m r move := by
  have h := Nat.mul_le_mul_left ((m+1)*r) (core_le n m)
  refine h.trans ?_
  unfold extra probeFee
  rw [show (m+1)*r*(2*fee n m) = 2*(r*fee n m+m*(r*fee n m)) by ring]
  have sub : r*fee n m ≤ r*fee n m+scalarFee n m+move := by omega
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left m sub) _)

/-- Retain the entire earlier invoice, including its old serial
allowance. Even counting the new core separately costs at most
twice that invoice on the passing branch and zero on failure. -/
theorem invoice_le (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α) :
    sessionCost n g s ≤ 2*invoice x n g s k marker move select := by
  cases bad : (HeadTape.screen g s.input false).1 with
  | true => simp only [sessionCost,bad,if_true,Nat.zero_le]
  | false =>
    rw [Serial.accept x n g s k marker move select bad]
    simp only [sessionCost,bad,Bool.false_eq_true,if_false]
    exact (all_plays_le n m s.steps move).trans (by omega)

theorem rest_le (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α) (a b c : ℕ) :
    sessionCost n g s ≤ 2*(a+(b+(c+invoice x n g s k marker move select))) := by
  have h := invoice_le x n g s k marker move select
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.all_plays_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.invoice_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.rest_le
