import URMFeedLoad
import URMRosterPump

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits Emit.Feed

variable {b n k m j : ℕ}

/-- A linear part of the side charge covers the entire row.
Use the uniform header allowance even on a zero-slot estimate. -/
theorem load_le (b n m d : ℕ) :
    loadFee b n m ≤ 64*sideCost (b+m) (fieldWidth b n m) d + 100 := by
  let w := fieldWidth b n m
  let l := b+m
  let p := 6*(d+1)+(6*w+2)+2+2+1
  have h : l*p ≤ l*(l*p+2+1) := by
    by_cases z : l = 0
    · simp [z]
    · exact Nat.mul_le_mul_left _ (by
        have v : p ≤ l*p := le_mul_of_one_le_left (Nat.zero_le _) (by omega)
        omega)
  change 86*rowWidth b n m+11*(3*b+m+3)+67 ≤ 64*(l*(l*p+2+1))+100
  refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left 64 h) (le_refl 100))
  rw [row_span]
  unfold l p w
  ring_nf
  omega

theorem loaded_single (s : Row b n m) :
    unaryWork s + loadFee b n m ≤ 132*insertCharge s := by
  have pos : 1 ≤ Fintype.card (Code (Introduce.Domain s)) := by
    rw [← Finset.card_univ]
    exact Finset.card_pos.mpr ⟨fun _ => 0,Finset.mem_univ _⟩
  have prev : insertPrice b n m ≤ insertCharge s := by
    unfold insertCharge
    exact (le_mul_of_one_le_left (Nat.zero_le _) pos).trans (Nat.le_add_left _ _)
  have one := unary_le s
  have two := load_le b n m (slotDepth b b (m+1))
  unfold insertPrice at prev
  omega

theorem loaded_joint (s : Row b n m) (t : Row b k j) :
    binaryWork s t + loadFee b n m + loadFee b k j ≤ 132*joinCharge s t := by
  have prev : CodeGen.joinPrice b n k m j ≤ joinCharge s t := by
    unfold joinCharge
    exact (le_mul_of_one_le_left (Nat.zero_le _) (join_pos s t)).trans (Nat.le_add_left _ _)
  have one := binary_le s t
  have two := load_le b n m (slotDepth b b (m+j))
  have three := load_le b k j (slotDepth b b (m+j))
  unfold CodeGen.joinPrice at prev
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.load_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.loaded_single
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.loaded_joint
