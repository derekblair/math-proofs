import MathProofs.DyadicRank.MomentPostTree

/-! Even the tip now leaves an image at the head. The right child
uses the suffix one row further along. -/
noncomputable section
namespace DyadicRank.MomentResident
open MomentKey (Plan)
open MomentPost (slots)
variable {n : ℕ}

def Fits (B : ℕ) : Plan n → ℕ → Prop
  | .tip _, m => B ≤ m
  | .fork _ _ l r, m => Fits B l m ∧ B ≤ m ∧ Fits B r (m-B)

theorem fits_iff (B : ℕ) (P : Plan n) (m : ℕ) : Fits B P m ↔ (slots P+1)*B ≤ m := by
  induction P generalizing m with
  | tip S => simp [Fits,slots]
  | fork D S l r ihl ihr =>
    have he (a b : ℕ) : max a b * B = max (a*B) (b*B) := by
      rcases le_total a b with h|h
      · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_right _ h)]
      · rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_right _ h)]
    rw [Fits,ihl,ihr,slots]
    simp only [Nat.add_mul,Nat.one_mul,he]
    omega

end DyadicRank.MomentResident
