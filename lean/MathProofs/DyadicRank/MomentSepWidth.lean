import MathProofs.DyadicRank.MomentSepPoll

/-! Compare complete coefficients, including repeated occurrences.
The sum of seven masked charges fits even before taking the minimum. -/
noncomputable section
namespace DyadicRank.MomentSep
open Batch (bits)
open MomentTrial (base)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ} {N G : Input n}

theorem leaf_le (o : Order (Fin n)) (he : Arena.entries G ≤ Arena.entries N)
    (M : ℕ) (w : Rows n p) :
    MomentFive.units o G M w ≤ base N+n^3 :=
  Nat.add_le_add (Nat.add_le_add_left he _) (MomentScout.score_le _ _ _ _)

theorem seven_le (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (f : Flag n)
    (M : ℕ) (w : Rows n p) :
    (seven o N S f M w).units ≤ 7*(base N+n^3) := by
  refine (count w (leaf_le o (star_le N S) M)
    (leaf_le o (side_le N S f false) M) (leaf_le o (side_le N S f true) M)).trans ?_
  omega

def width (h i : ℕ) := 3*h+i+5

theorem fits_width (N : Input n) :
    7*(base N+n^3) < 2^width (bits n) (bits (Arena.entries N)) := by
  let h := 3*bits n+bits (Arena.entries N)
  have hs : n < 2^h := (Batch.lt_two_pow n).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold h; omega))
  have he : Arena.entries N < 2^h := (Batch.lt_two_pow _).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ _))
  have hc : n^3 ≤ 2^h := by
    refine (Nat.pow_le_pow_left (Batch.lt_two_pow n).le 3).trans ?_
    rw [← pow_mul,Nat.mul_comm (bits n)]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  change 7*(base N+n^3) < 2^(h+5)
  rw [pow_add,show (2:ℕ)^5 = 32 by decide,base]
  omega

end DyadicRank.MomentSep
