import MathProofs.DyadicRank.MomentOrbitPins

/-! Intersect the two older caps with the product of the numbers
of representative vertices and representative roles. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve.Pinned
variable {n p M : ℕ}

def fixedSites (ρ : Fin n → Fin n) := univ.filter fun x => ρ x = x

def orbitCap (N : Input n) (M : ℕ) (w : Rows n p) (ρ : Fin n → Fin n) :=
  min (min (pinSupport N M w) (pinCap n (Arena.entries N) p p))
    ((2+(middleHeads M w).card)*(fixedSites ρ).card)

theorem orbitPins_product (d : PinDegrees n) {w : Rows n p} (hw : ∀ j, small M (w j))
    (ρ : Fin n → Fin n) :
    (orbitPins d M w ρ).card ≤ (2+(middleHeads M w).card)*(fixedSites ρ).card := by
  let a : Finset (Role p) := univ.image (@Sum.inl Bool (Fin p))
  have ha : a.card ≤ 2 := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_bool]
  have hk : (middleKeys M w).card ≤ (middleHeads M w).card := by
    rw [middleKeys]
    exact card_image_le
  have h : orbitPins d M w ρ ⊆ (a ∪ middleKeys M w) ×ˢ fixedSites ρ := by
    rintro ⟨j,x⟩ hx
    obtain ⟨hs,hf⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_union.mpr ?_,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
    cases j with
    | inl b => exact Or.inl (mem_image.mpr ⟨b,mem_univ _,rfl⟩)
    | inr i =>
      have he : (Sum.inr (leader M w i) : Role p) = Sum.inr i :=
        ((keys_iff hw _).mp (mem_filter.mp hs).1).2
      exact Or.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,Sum.inr.inj he⟩,rfl⟩)
  refine (card_le_card h).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add ha hk))

theorem orbitPins_le (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j))
    (hp : 0 < p) (ρ : Fin n → Fin n) :
    (orbitPins (pinDegrees N) M w ρ).card ≤ orbitCap N M w ρ := by
  have hs : orbitPins (pinDegrees N) M w ρ ⊆ sparsePins (pinDegrees N) M w := filter_subset _ _
  exact le_min ((card_le_card hs).trans (le_min (sparsePins_support N hw hp)
    (sparsePins_raw N hw hp))) (orbitPins_product _ hw ρ)

theorem fixedSites_one {f : Fin n → Fin n} (hf : ∀ x y, ∃ i : ℕ, f^[i] x = y) :
    (fixedSites (leastImage f)).card ≤ 1 := by
  have h (x : Fin n) (hx : x ∈ fixedSites (leastImage f)) (y : Fin n) : x ≤ y := by
    obtain ⟨i,hi⟩ := hf x y
    exact ((mem_filter.mp hx).2.symm.trans_le (leastImage_le f x i)).trans_eq hi
  exact card_le_one.mpr fun x hx y hy => le_antisymm (h x hx y) (h y hy x)

end DyadicRank.Cache.Slots.Deferred.Direct
