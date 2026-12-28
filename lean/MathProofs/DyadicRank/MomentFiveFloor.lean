import MathProofs.DyadicRank.MomentFiveBlocks

/-! If the old choice is keyed, the fifth comparison can only trade
sizing the keyed program for paying the record allowance. This lower
bound concerns the stated charges after the selector probe succeeds. -/
noncomputable section
namespace DyadicRank.MomentFive
open Batch (bits)
open MomentLocal (reduced root)
open MomentResident (space)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

theorem local_lower (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (h : choose o N M w = true) (s : Cells) :
    records N ≤ (solve o N M w s).2 := by
  have he : 1 ≤ recordRate (bits n) := by unfold recordRate; omega
  rw [local_eq o N M w s h]
  exact (Nat.le_mul_of_pos_right _ he).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

theorem floor (o : Order (Fin n)) (N : Input n) {w : Rows n p}
    (hw : ∀ j, small M (w j))
    (ha : root o (reduced N M w) p < walks (reduced N M w))
    (hb : root o (reduced N M w) p < (MomentFusion.plan N).volume)
    (hu : root o (reduced N M w) p < (MomentRediscover.panel (reduced N M w)).volume)
    (s : Cells) (hs : space o (reduced N M w) p ≤ s.length) :
    min (records N) (root o (reduced N M w) p) ≤ (run o N M w s).2 := by
  have ht : ¬ MomentRediscover.choose o N M w = true := fun h => (not_le.mpr hu)
    (((MomentRediscover.prefer_iff o N (reduced N M w) p).mp h).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  rw [proceed o N w hw s hs]
  let t := (MomentResident.scan o (reduced N M w) p s).tape
  have he : min (records N) (root o (reduced N M w) p) ≤ (solve o N M w t).2 := by
    by_cases h : choose o N M w = true
    · exact (min_le_left _ _).trans (local_lower o N M w h t)
    rw [old_eq o N M w t h,MomentRediscover.fallback o N w hw t ht]
    exact (min_le_right _ _).trans ((MomentFusion.key_lower o N hw ha hb).2 t)
  exact he.trans (Nat.le_add_left _ _)

theorem forced (o : Order (Fin n)) (N : Input n) {w : Rows n p}
    (hw : ∀ j, small M (w j))
    (ha : root o (reduced N M w) p < walks (reduced N M w))
    (hb : root o (reduced N M w) p < (MomentFusion.plan N).volume)
    (hu : root o (reduced N M w) p < (MomentRediscover.panel (reduced N M w)).volume)
    (hi : root o (reduced N M w) p < records N) :
    (root o (reduced N M w) p+1)*2 ≤ request o N M w := by
  have ht : ¬ choose o N M w = true := fun h => (not_le.mpr hi)
    (((prefer_iff o N (reduced N M w) p).mp h).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  rw [request,ite_eq_right ht]
  exact (MomentRediscover.keyed o N hw ha hb hu).1

end DyadicRank.MomentFive
