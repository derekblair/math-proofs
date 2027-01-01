import MathProofs.DyadicRank.MomentChoiceBranch
import MathProofs.DyadicRank.MomentLocalFilter

/-! Count filtering on the original lists and the selector on the
survivors. The sum is affine in order and original raw length. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Batch (bits)
open MomentPrune (build buildPrice)
open MomentLocal (reduced)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M e z : ℕ}

def front (n e h u p : ℕ) := buildPrice n e h u p + price n e h p

def frontRate (h u p : ℕ) := front 0 0 h u p + front 1 0 h u p + front 0 1 h u p

set_option maxHeartbeats 1200000 in
theorem affine (n e h u p : ℕ) :
    front n e h u p + (n+e)*front 0 0 h u p =
      front 0 0 h u p + n*front 1 0 h u p + e*front 0 1 h u p := by
  unfold front buildPrice price MomentPrune.scanPrice MomentWidth.survey
    MomentLevel.charge MomentLevel.scan MomentLevel.addressFee MomentKey.setupCost MomentKey.planLimit
  ring

theorem front_bound (N : Input n) (o : Order (Fin n)) {w : Rows n p} (hw : ∀ j, small M (w j))
    (hn : n+1 ≤ z) (he : Arena.entries N ≤ z) :
    (build N M w).2 + (survey o (reduced N M w) p).2 ≤ z*frontRate (bits n) (bits M) p := by
  have h : Arena.entries (reduced N M w) ≤ Arena.entries N := MomentPrune.entries_le _ _
  have hs : price n (Arena.entries (reduced N M w)) (bits n) p ≤
      price n (Arena.entries N) (bits n) p := by
    unfold price MomentLevel.charge MomentLevel.scan MomentWidth.survey
    gcongr
  have ht := (survey_bound o (reduced N M w) p).trans hs
  have ha := affine n (Arena.entries N) (bits n) (bits M) p
  have hc := Nat.add_le_add (MomentPrune.build_spec N hw).2 ht
  refine hc.trans (((Nat.le_add_right _ _).trans_eq ha).trans ?_)
  rw [frontRate,Nat.mul_add z,Nat.mul_add z]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega))
    (Nat.mul_le_mul_right _ (by omega))) (Nat.mul_le_mul_right _ he)

end DyadicRank.MomentChoice
