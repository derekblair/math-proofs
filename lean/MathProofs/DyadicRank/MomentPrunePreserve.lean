import MathProofs.DyadicRank.MomentPruneFilter

/-! The pruning argument works on individual assignment weights.
Hence every pin is preserved even when signed contributions cancel. -/
noncomputable section
namespace DyadicRank.MomentPrune
open Cache.Slots.Deferred.Direct
open Finset Route Sieve Sieve.Pinned
variable {n p M : ℕ}

theorem summand_eq (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j))
    (x y : Fin n) (f : Fin p → Fin n) :
    summand (prune (masks (pinDegrees N) M w) N) w x y f = summand N w x y f := by
  let s := masks (pinDegrees N) M w
  by_cases h : ∀ i, keep s x (f i) = true ∧ keep s (f i) y = true
  · change summand (prune s N) w x y f = summand N w x y f
    simp only [summand,mem_prune,fun i => (h i).1,fun i => (h i).2,and_true]
  · have hz : summand N w x y f = 0 := by
      by_contra hne
      exact h (keep_nonzero N hw hne)
    rw [hz]
    unfold summand
    split
    · exact if_neg fun hf => h fun i => ⟨((mem_prune _ _ _ _).mp (hf.2 i).2.2.1).2,
        ((mem_prune _ _ _ _).mp (hf.2 i).2.2.2).2⟩
    · rfl

theorem entry_eq (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j)) :
    Pinned.entry (prune (masks (pinDegrees N) M w) N) w = Pinned.entry N w := by
  funext j a
  simp only [Pinned.entry,summand_eq N hw]

end DyadicRank.MomentPrune
