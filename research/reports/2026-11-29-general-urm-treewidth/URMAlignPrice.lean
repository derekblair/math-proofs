import URMAlignGate

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits
open Sequential.Serial (forkFee)

theorem side_floor (l w d : ℕ) :
    l*(6*w+13) ≤ sideCost l w d := by
  by_cases h : l = 0
  · simp [h]
  unfold sideCost
  apply Nat.mul_le_mul_left
  have k := le_mul_of_one_le_left (Nat.zero_le (6*(d+1)+(6*w+2)+2+2+1))
    (show 1 ≤ l by omega)
  omega

theorem side_linear (l w d : ℕ) : 13*l ≤ sideCost l w d := by
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left l (show 13 ≤ 6*w+13 by omega)).trans (side_floor l w d)

theorem dense_linear (h d : ℕ) : 6*h ≤ paddedCost h d := by
  rw [Nat.mul_comm]
  unfold paddedCost
  exact Nat.mul_le_mul_left _ (by omega)

theorem child_le (b n m q j d : ℕ) :
    childFee b n m q j ≤ 16*sideCost (b+m) (fieldWidth b n m) d + 3*(q+j)+12 := by
  have k := Nat.mul_le_mul_left 16 (side_floor (b+m) (fieldWidth b n m) d)
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add k (le_refl (3*(q+j)))) (le_refl 12))
  simp only [childFee,forkFee,span,Emit.Feed.row_span]
  ring_nf
  omega

theorem unary_le (b n m : ℕ) :
    unaryFee b n m + Offer.keepFee (b+(m+1)) (slotDepth b b (m+1)) ≤ 32*insertPrice b n m := by
  let d := slotDepth b b (m+1)
  have row := child_le b n m (m+1) 0 d
  have words := Offer.fee_le (b+(m+1)) d
  have keep := Offer.keep_le (b+(m+1)) d
  have s := side_linear (b+m) (fieldWidth b n m) d
  have r := dense_linear (b+(m+1)) d
  simp only [unaryFee,insertPrice,forkFee]
  omega

theorem pair_le (b n k m j : ℕ) :
    pairFee b n k m j + Offer.keepFee (b+(m+j)) (slotDepth b b (m+j)) ≤ 32*CodeGen.joinPrice b n k m j := by
  let d := slotDepth b b (m+j)
  have left := child_le b n m (m+j) j d
  have right := child_le b k j 0 0 d
  have words := Offer.fee_le (b+(m+j)) d
  have keep := Offer.keep_le (b+(m+j)) d
  have s := side_linear (b+m) (fieldWidth b n m) d
  have t := side_linear (b+j) (fieldWidth b k j) d
  have r := dense_linear (b+(m+j)) d
  simp only [pairFee,CodeGen.joinPrice,forkFee]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.side_floor
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.side_linear
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.dense_linear
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.child_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.unary_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.pair_le
