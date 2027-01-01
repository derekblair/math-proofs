import URMWireForget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
open KeyBits Routing
open Sequential.Serial (forkFee passFee)

variable {b n m : ℕ}

theorem size (b n m : ℕ) :
    let w := fieldWidth b n m
    rowWidth b n m = 2*b+gap m w+(b+m)*w := by
  intro w
  simp only [rowWidth,spanBits_eq,gap,w]
  ring

theorem edge_le (n m : ℕ) (x y : Fin b) :
    edgeFee b n m x.val y.val ≤ 108*rowWidth b n m+51 := by
  let w := fieldWidth b n m
  have ww : w ≤ (b+m)*w :=
    le_mul_of_one_le_left (Nat.zero_le _) (by have hx := x.isLt; omega)
  have atMost (i : Fin b) : i.val*(w+4) ≤ (b+m)*w+4*b := by
    rw [mul_add,mul_comm i.val 4]
    exact Nat.add_le_add (Nat.mul_le_mul_right w (by omega)) (by omega)
  have hx := atMost x
  have hy := atMost y
  simp only [edgeFee,setup,testFee,rankFee,forkFee,passFee,size,w] at *
  omega

theorem forget_le (n m : ℕ) (x : Fin b) :
    forgetFee b n m x.val ≤ 80*rowWidth b n m+27 := by
  simp only [forgetFee,setup,forkFee,passFee,size]
  omega

/-- Price both decisions, plus a fork of the two allocator tags.
Their combined length is at most the length of the two masks. -/
def pairFee (b n m x y : ℕ) := forkFee (x+1+(y+1))+2*edgeFee b n m x y

theorem pair_le (n m : ℕ) (x y : Fin b) :
    pairFee b n m x.val y.val ≤ 234*rowWidth b n m+105 := by
  have h := edge_le n m x y
  have shape := size b n m
  unfold pairFee forkFee
  omega

theorem allowance (x y : Fin b) (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    pairFee b n m x.val y.val ≤ 234*keyWidth b ∧
      forgetFee b n m x.val ≤ 80*keyWidth b := by
  have h := frame_length hn hm
  have p := pair_le n m x y
  have f := forget_le n m x
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.edge_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.forget_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.pair_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.allowance
