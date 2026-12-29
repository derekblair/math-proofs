import URMReverseBankSpace
import URMReverseBankLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
open Dense

private theorem product {R a b c : ℕ} (x : a ≤ R) (y : b ≤ c*R) :
    a*b ≤ c*(R*R) :=
  (Nat.mul_le_mul x y).trans (show R*(c*R) = c*(R*R) by ring).le

/-- The bank switches once per dense row. Count the entire
switch array on every row, even if one side is empty. -/
theorem cubic (k q n m H R : ℕ) (base : 2 ≤ R) (vertices : q ≤ R) (pairs : H ≤ R)
    (edges : m ≤ R) (word : k+1 ≤ R) (field : n+1 ≤ R) :
    extra k q n m H ≤ 64*(R*R*R) ∧
    room ((k+1)+(k+1)) n m (H-m) H ≤ 64*(R*R*R) := by
  let d := (k+1)+(k+1)
  have dbl : d ≤ 2*R := by unfold d; omega
  have wid : width n ≤ 3*R := by unfold width; omega
  have tags := product pairs dbl
  have data := product pairs wid
  have gen := product vertices (Nat.mul_le_mul_left 5 word)
  have sq := Nat.le_mul_of_pos_right R (show 0 < R by omega)
  have cube := Nat.le_mul_of_pos_right (R*R) (show 0 < R by omega)
  have bank : area d n m (H-m) ≤ 6*(R*R) := by
    have a := product edges (show d+(2+(n+1))+2 ≤ 5*R by unfold width at wid; omega)
    unfold area
    omega
  have switches : H*partitionCost d n m (H-m) ≤ 19*(R*R*R) := by
    have per : partitionCost d n m (H-m) ≤ 19*(R*R) := by rw [switch_price]; omega
    calc
      _ ≤ R*(19*(R*R)) := Nat.mul_le_mul pairs per
      _ = _ := by ring
  change setupCost d n m (H-m) H + q*(5*(k+1)) ≤ 64*(R*R*R) ∧
    room d n m (H-m) H ≤ 64*(R*R*R)
  unfold setupCost room
  constructor <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.cubic
