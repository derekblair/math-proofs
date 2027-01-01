import MathProofs.DyadicRank.StoredCoeffHalf
import MathProofs.DyadicRank.StoredNetSquareLayers

/-! Use the biased digits of the three fixed packed integers directly.
The magnitude bounds hold for any digit, even at the smallest odd
prime and before any reduction. No table of field words is required. -/
noncomputable section
namespace DyadicRank.StoredCoeff
open Rank48 (Ix post)
variable {b q : ℕ} [Fact q.Prime]

def lhs (b q r : ℕ) (a : Ix) := Bits.reduce b q 3 (Rank48.left r a)
def rhs (b q r : ℕ) (a : Ix) := Bits.reduce b q 2 (Rank48.right r a)
def out (b q r : ℕ) (a : Ix) := scaled b q (post r a)

theorem lhs_spec (hq : q ≤ 2^b) (r : ℕ) (a : Ix) :
    lhs b q r a = ((Rank48.left r a : ZMod q).val,12*(b+1)) := by
  have h (t : ℕ) : (((t%8 : ℕ) : ℤ)-2).natAbs < 2^3 := by omega
  rw [lhs,Bits.reduce_spec b hq 3 (Rank48.left r a) (by unfold Rank48.left; exact h _)]
  congr 1
  ring

theorem rhs_spec (hq : q ≤ 2^b) (r : ℕ) (a : Ix) :
    rhs b q r a = ((Rank48.right r a : ZMod q).val,8*(b+1)) := by
  have h (t : ℕ) : (((t%4 : ℕ) : ℤ)-1).natAbs < 2^2 := by omega
  rw [rhs,Bits.reduce_spec b hq 2 (Rank48.right r a) (by unfold Rank48.right; exact h _)]
  congr 1
  ring

theorem out_spec (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (r : ℕ) (a : Ix) :
    out b q r a = ((StoredFast.weight4 q r a).val,24*(b+1)) := by
  have h (t : ℕ) : (((t%32 : ℕ) : ℤ)-8).natAbs < 2^5 := by omega
  exact scaled_spec hq ho (post r a) (by unfold post; exact h _)

end DyadicRank.StoredCoeff
