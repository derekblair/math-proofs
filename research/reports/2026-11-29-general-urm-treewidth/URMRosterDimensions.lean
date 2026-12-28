import URMFrameCapacity
import URMRosterLoadFee

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open Stream.Returns (Head)
open Sequential.Serial.Memory.Frame (capacityTapes capacity_eq initPrice initPrice_le)
open KeyBits
open Emit.Feed (loadFee)

/-- Regenerate both dimension tapes from one positional word.
The initial fork preserves that word for the next group. -/
structure Dims where
  original : Head
  slots : Head
  digit : Head
  work : ℕ

def dimensions (a : Head) : Dims :=
  let u := Emit.Feed.clock a
  let k := capacityTapes u.made.live
  ⟨u.kept,⟨k.first,[]⟩,⟨k.second,[]⟩,u.work+k.cost⟩

def dimensionFee (b : ℕ) := 18*b+3+initPrice b

theorem dimensions_eq (a : Head) (b : ℕ) (ha : a.live.length = b) :
    dimensions a = ⟨a,Emit.timer b,Emit.timer (depth b),dimensionFee b⟩ := by
  obtain ⟨kept,made,fee⟩ := Emit.Feed.clock_eq a
  simp only [dimensions,kept,made,fee,ha,capacity_eq,Emit.timer,dimensionFee]

theorem dimension_le (b m w d : ℕ) :
    dimensionFee b + 4 ≤ 43*(sideCost (b+m) w d+1) := by
  have small : b*(b*13+3) ≤ sideCost (b+m) w d := by
    unfold sideCost
    have h := Nat.mul_le_mul (show b ≤ b+m by omega)
      (show 13 ≤ 6*(d+1)+(6*w+2)+2+2+1 by omega)
    exact Nat.mul_le_mul (by omega) (by omega)
  have sq : b ≤ b*b := by
    by_cases h : b = 0
    · simp [h]
    · exact le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  have fee := initPrice_le b
  unfold dimensionFee
  refine le_trans ?_ (Nat.mul_le_mul_left 43 (Nat.add_le_add small (le_refl 1)))
  ring_nf at sq fee ⊢
  omega

variable {b n k m j : ℕ}

theorem seeded_single (s : Row b n m) :
    unaryWork s + loadFee b n m + dimensionFee b + 2 ≤ 175*insertCharge s := by
  have pos : 1 ≤ Fintype.card (Code (Introduce.Domain s)) := by
    rw [← Finset.card_univ]
    exact Finset.card_pos.mpr ⟨fun _ => 0,Finset.mem_univ _⟩
  have prev : insertPrice b n m ≤ insertCharge s := by
    unfold insertCharge
    exact (le_mul_of_one_le_left (Nat.zero_le _) pos).trans (Nat.le_add_left _ _)
  have load := loaded_single s
  have dim := dimension_le b m (fieldWidth b n m) (slotDepth b b (m+1))
  unfold insertPrice at prev
  omega

theorem seeded_joint (s : Row b n m) (t : Row b k j) :
    binaryWork s t + loadFee b n m + loadFee b k j + dimensionFee b + 4 ≤ 175*joinCharge s t := by
  have prev : CodeGen.joinPrice b n k m j ≤ joinCharge s t := by
    unfold joinCharge
    exact (le_mul_of_one_le_left (Nat.zero_le _) (join_pos s t)).trans (Nat.le_add_left _ _)
  have load := loaded_joint s t
  have dim := dimension_le b m (fieldWidth b n m) (slotDepth b b (m+j))
  unfold CodeGen.joinPrice at prev
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.dimensions_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.dimension_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.seeded_single
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.seeded_joint
