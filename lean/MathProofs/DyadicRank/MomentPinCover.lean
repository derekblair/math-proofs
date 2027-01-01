import MathProofs.DyadicRank.MomentPinRestore

/-! Cover the candidate set by three rectangles. Only fixed points
of the representative map are needed for the middle rectangle. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve Sieve.Pinned
variable {n p M : ℕ}

def middleHeads (M : ℕ) (w : Rows n p) :=
  (univ : Finset (Fin p)).filter fun i => leader M w i = i

def middleKeys (M : ℕ) (w : Rows n p) : Finset (Role p) :=
  (middleHeads M w).image Sum.inr

theorem middleHeads_le (M : ℕ) (w : Rows n p) : (middleHeads M w).card ≤ p := by
  simpa only [Fintype.card_fin] using card_le_univ (middleHeads M w)

theorem sparsePins_cover (d : PinDegrees n) {w : Rows n p} (hw : ∀ j, small M (w j)) :
    sparsePins d M w ⊆
      (({Sum.inl false} : Finset (Role p)) ×ˢ aboveCount d.outCount p) ∪
      (({Sum.inl true} : Finset (Role p)) ×ˢ aboveCount d.inCount p) ∪ (middleKeys M w ×ˢ d.mid) := by
  rintro ⟨j,x⟩ h
  obtain ⟨hk,hx⟩ := mem_filter.mp h
  cases j with
  | inl a =>
    cases a
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_product.mpr ⟨mem_singleton_self _,hx⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
        (mem_product.mpr ⟨mem_singleton_self _,hx⟩))))
  | inr i =>
    have he : (Sum.inr (leader M w i) : Role p) = Sum.inr i := ((keys_iff hw _).mp hk).2
    have hi : i ∈ middleHeads M w := mem_filter.mpr ⟨mem_univ _,Sum.inr.inj he⟩
    exact mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,hx⟩))

theorem sparsePins_rectangles (d : PinDegrees n) {w : Rows n p} (hw : ∀ j, small M (w j)) :
    (sparsePins d M w).card ≤ (aboveCount d.outCount p).card + (aboveCount d.inCount p).card +
      (middleHeads M w).card*d.mid.card := by
  refine (card_le_card (sparsePins_cover d hw)).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add ((card_union_le _ _).trans ?_) ?_
  · simp only [card_product,card_singleton,one_mul,le_refl]
  · rw [card_product,middleKeys]
    exact Nat.mul_le_mul_right _ card_image_le

end DyadicRank.Cache.Slots.Deferred.Direct
