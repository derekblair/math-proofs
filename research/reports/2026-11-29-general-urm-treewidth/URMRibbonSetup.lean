import URMRibbonGate

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing

theorem cell_ge (n m : ℕ) :
    m*m+2*m+n+3 = cellBits n m := by unfold cellBits width; ring

theorem bank_square (n m : ℕ) : bankSize n m ≤ cellBits n m*cellBits n m := by
  have h := cell_ge n m
  exact Nat.mul_le_mul (show m ≤ cellBits n m by omega)
    (show 2+(n+1) ≤ cellBits n m by omega)

theorem setup_le (B n m g : ℕ) :
    setup B n m g ≤ 128*cellBits n m+32*bankSize n m+23*g+18 := by
  have h := cell_ge n m
  have a := score_le B m
  have b := size_le n m
  unfold setup forkFee
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.cell_ge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.bank_square
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.setup_le
