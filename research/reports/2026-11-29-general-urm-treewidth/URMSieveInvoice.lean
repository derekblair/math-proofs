import URMMillInvoice
import URMSieveSession

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

open Dense Linker
variable {m : ℕ} {α : Type}

/-- The score comparisons, field pass and final mask fit alongside
the opening and probe cores, still within twice the old allowance. -/
theorem arithmetic_le (n m r move : ℕ) :
    r*Mill.coreCost n m + m*perProbe n m r ≤ 2*extra n m r move := by
  have a : r*Mill.coreCost n m ≤ 2*(r*fee n m) := by
    rw [mul_left_comm 2 r]
    exact Nat.mul_le_mul_left r (Mill.core_le n m)
  have b : perProbe n m r ≤ 2*(probeFee n m r+move) := by
    have h := cost_le n m
    unfold perProbe probeFee
    omega
  rw [extra,mul_add,mul_left_comm 2 m]
  exact Nat.add_le_add a (Nat.mul_le_mul_left m b)

theorem invoice_le (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α) :
    session n g s ≤ 2*invoice x n g s k marker move select := by
  rw [session_eq]
  cases bad : (HeadTape.screen g s.input false).1 with
  | true => exact Nat.zero_le _
  | false =>
    rw [Serial.accept x n g s k marker move select bad]
    exact (arithmetic_le n m s.steps move).trans (by omega)

theorem rest_le (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α) (a b c : ℕ) :
    session n g s ≤ 2*(a+(b+(c+invoice x n g s k marker move select))) := by
  have h := invoice_le x n g s k marker move select
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.arithmetic_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.invoice_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.rest_le
