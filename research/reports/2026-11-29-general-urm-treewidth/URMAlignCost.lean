import URMAlignSetup

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits Emit.Feed
variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j)

def oneWork := oneSetup b n m + Fintype.card (Code (Introduce.Domain s))*
  (singleFee b n m+(unaryFee b n m+Offer.keepFee (b+(m+1)) (slotDepth b b (m+1))))
def twoWork := twoSetup b n k m j + joinVisits s t*
  (jointFee b n k m j+(pairFee b n k m j+Offer.keepFee (b+(m+j)) (slotDepth b b (m+j))))

/-- Also include the original bank and circuit tally, even on a
group where the insertion slot will turn out to be occupied. -/
def oneBill := insertCharge s + oneWork s
def twoBill := joinCharge s t + twoWork s t

theorem one_le :
    oneBill s + loadFee b n m + dimensionFee b + 2 ≤ 224*insertCharge s := by
  have init := oneSetup_le s
  have prev := seeded_single s
  have extra := Nat.mul_le_mul_left (Fintype.card (Code (Introduce.Domain s))) (unary_le b n m)
  rw [mul_left_comm _ 32] at extra
  unfold oneBill oneWork
  rw [Nat.mul_add]
  unfold Roster.unaryWork insertCharge at prev
  unfold insertCharge at init ⊢
  omega

theorem two_le :
    twoBill s t + loadFee b n m + loadFee b k j + dimensionFee b + 4 ≤ 224*joinCharge s t := by
  have init := twoSetup_le s t
  have prev := seeded_joint s t
  have extra := Nat.mul_le_mul_left (joinVisits s t) (pair_le b n k m j)
  rw [mul_left_comm _ 32] at extra
  unfold twoBill twoWork
  rw [Nat.mul_add]
  unfold Roster.binaryWork joinCharge at prev
  unfold joinCharge at init ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.one_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.two_le
