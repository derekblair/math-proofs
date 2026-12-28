import URMAlignMeter
import URMAlignPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits
open Sequential.Serial (forkFee)

def oneSetup (b n m : ℕ) := measureFee b n m + (3*(m+1)+5*b+2)
def twoSetup (b n k m j : ℕ) := measureFee b n m + measureFee b k j + (3*(m+j)+5*b+2)

theorem measure_le (b n m d : ℕ) :
    measureFee b n m ≤ 16*sideCost (b+m) (fieldWidth b n m) d + 6 := by
  have h := Nat.mul_le_mul_left 16 (side_floor (b+m) (fieldWidth b n m) d)
  refine le_trans ?_ (Nat.add_le_add h (le_refl 6))
  simp only [measureFee,forkFee,Emit.Feed.row_span]
  ring_nf
  omega

variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j)

theorem oneSetup_le : oneSetup b n m ≤ 16*insertCharge s := by
  have pos : 1 ≤ Fintype.card (Code (Introduce.Domain s)) := by
    rw [← Finset.card_univ]
    exact Finset.card_pos.mpr ⟨fun _ => 0,Finset.mem_univ _⟩
  have prev : insertPrice b n m ≤ insertCharge s := by
    unfold insertCharge
    exact (le_mul_of_one_le_left (Nat.zero_le _) pos).trans (Nat.le_add_left _ _)
  have h := measure_le b n m (slotDepth b b (m+1))
  have e := dense_linear (b+(m+1)) (slotDepth b b (m+1))
  unfold insertPrice at prev
  unfold oneSetup
  omega

theorem twoSetup_le : twoSetup b n k m j ≤ 16*joinCharge s t := by
  have prev : CodeGen.joinPrice b n k m j ≤ joinCharge s t := by
    unfold joinCharge
    exact (le_mul_of_one_le_left (Nat.zero_le _) (join_pos s t)).trans (Nat.le_add_left _ _)
  have h := measure_le b n m (slotDepth b b (m+j))
  have g := measure_le b k j (slotDepth b b (m+j))
  have e := dense_linear (b+(m+j)) (slotDepth b b (m+j))
  unfold CodeGen.joinPrice at prev
  unfold twoSetup
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.measure_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.oneSetup_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.twoSetup_le
