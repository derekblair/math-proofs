import MathProofs.DyadicRank.MomentPinCover

/-! Input-only and support-sensitive bounds on the number of solves.
The latter keeps the distinct arc count and middle multiplicity. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve Sieve.Pinned
variable {n p M : ℕ}

def pinCap (n e p l : ℕ) := 2*min n (e/p) + l*min n e

theorem sparsePins_le (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j)) (hp : 0 < p)
    {e l : ℕ} (he : arcCount N ≤ e) (hl : (middleHeads M w).card ≤ l) :
    (sparsePins (pinDegrees N) M w).card ≤ pinCap n e p l := by
  let d := pinDegrees N
  have ho : ∑ x, d.outCount x ≤ e := he
  have hi : ∑ x, d.inCount x ≤ e := (arcCount_in N).trans_le he
  have hm : d.mid.card ≤ min n e := by
    have ht := aboveCount_le (by decide : 0 < 1) ho
    rw [Nat.div_one] at ht
    have hsub : d.mid ⊆ aboveCount d.outCount 1 := inter_subset_left
    exact (card_le_card hsub).trans ht
  rw [pinCap,two_mul]
  exact (sparsePins_rectangles d hw).trans
    (Nat.add_le_add (Nat.add_le_add (aboveCount_le hp ho) (aboveCount_le hp hi))
      (Nat.mul_le_mul hl hm))

def pinSupport (N : Input n) (M : ℕ) (w : Rows n p) :=
  min (supportSize w) (pinCap n (arcCount N) p (middleHeads M w).card)

theorem sparsePins_support (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    (sparsePins (pinDegrees N) M w).card ≤ pinSupport N M w := by
  have h : sparsePins (pinDegrees N) M w ⊆ profileKeys M w := filter_subset _ _
  exact le_min ((card_le_card (h.trans (keys_subset hw))).trans_eq (activePins_card hw))
    (sparsePins_le N hw hp le_rfl le_rfl)

theorem sparsePins_raw (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    (sparsePins (pinDegrees N) M w).card ≤ pinCap n (Arena.entries N) p p :=
  sparsePins_le N hw hp (arcCount_le N) (middleHeads_le M w)

end DyadicRank.Cache.Slots.Deferred.Direct
