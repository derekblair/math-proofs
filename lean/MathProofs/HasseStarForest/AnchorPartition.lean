import MathProofs.HasseStarForest.StanleyIdentity

namespace HasseStarForest.AnchorPartition
open OracleResidue
noncomputable section
open scoped Classical

variable {X A : Type*} [Fintype X] [Fintype A]
abbrev Label (X : Type*) [Fintype X] := X ≃ Fin (Fintype.card X)

/-- Compress the positions occupied by the supplied anchors to consecutive ranks. -/
def compress (a : A ↪ X) (f : Label X) : Label A :=
  letI := LinearOrder.lift' (fun i => f (a i)) (f.injective.comp a.injective)
  (Fintype.orderIsoFinOfCardEq (α := A) rfl).symm.toEquiv

theorem compress_le (a : A ↪ X) (f : Label X) (i j : A) :
    compress a f i ≤ compress a f j ↔ f (a i) ≤ f (a j) := by
  let := LinearOrder.lift' (fun i => f (a i)) (f.injective.comp a.injective)
  exact (Fintype.orderIsoFinOfCardEq (α := A) rfl).symm.le_iff_le

theorem compress_eq (a : A ↪ X) (f : Label X) (g : Label A) :
    compress a f = g ↔ ∀ i j, g i ≤ g j → f (a i) ≤ f (a j) := by
  constructor
  · rintro rfl i j
    exact (compress_le a f i j).mp
  · intro h
    have hm : Monotone (g.symm.trans (compress a f)) := by
      intro i j hij
      exact (compress_le a f _ _).mpr (h _ _ (by simpa using hij))
    ext i : 1
    simpa using StanleyIdentity.eq_id_of_monotone _ hm (g i)

/-- A branch adds the chosen anchor chain to the original constraints. -/
def branch (r : X → X → Prop) (a : A ↪ X) (g : Label A) (f : Label X) : Prop :=
  (∀ x y, r x y → f x ≤ f y) ∧ ∀ i j, g i ≤ g j → f (a i) ≤ f (a j)

def split (r : X → X → Prop) (a : A ↪ X) :
    LinearExtensions X r ≃ Σ g : Label A, {f : Label X // branch r a g f} where
  toFun f := ⟨compress a f.val, f.val, f.property, (compress_eq a _ _).mp rfl⟩
  invFun p := ⟨p.2.val, p.2.property.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨g, f, hf, hg⟩
    obtain rfl := (compress_eq a f g).mpr hg
    rfl

theorem count_split (r : X → X → Prop) (a : A ↪ X) :
    Nat.card (LinearExtensions X r) =
      ∑ g : Label A, Nat.card {f : Label X // branch r a g f} := by
  rw [Nat.card_congr (split r a), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]


section Covers
variable [PartialOrder X] (a : A ↪ X)

/-- Edges still requiring a comparison after fixing the anchor order. -/
def residual (x y : X) : Prop :=
  x ⋖ y ∧ x ∉ Set.range a ∧ y ∉ Set.range a

/-- Select a last lower neighbour, or leave the left boundary open. -/
def lastBelow (g : Label A) (x : X) : Option A :=
  let s := Finset.univ.filter fun i => a i ⋖ x
  if h : s.Nonempty then some (s.exists_max_image g h).choose else none

/-- Select a first upper neighbour, or leave the right boundary open. -/
def firstAbove (g : Label A) (x : X) : Option A :=
  let s := Finset.univ.filter fun i => x ⋖ a i
  if h : s.Nonempty then some (s.exists_min_image g h).choose else none

def windows (g : Label A) (f : Label X) : Prop :=
  (∀ i j, g i ≤ g j → f (a i) ≤ f (a j)) ∧
  (∀ x i, lastBelow a g x = some i → f (a i) ≤ f x) ∧
  (∀ x i, firstAbove a g x = some i → f x ≤ f (a i))

theorem branch_iff (g : Label A) (f : Label X) :
    branch (· ≤ ·) a g f ↔ windows a g f ∧ ∀ x y, residual a x y → f x ≤ f y := by
  let : LocallyFiniteOrder X := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  constructor
  · rintro ⟨hm, hc⟩
    refine ⟨⟨hc, ?_, ?_⟩, fun x y h => hm x y h.1.le⟩
    · intro x i
      unfold lastBelow
      dsimp only
      split
      next h =>
          intro hi
          obtain rfl := Option.some.inj hi
          exact hm _ _ (Finset.mem_filter.mp
            (Finset.exists_max_image _ g h).choose_spec.1).2.le
      · simp
    · intro x i
      unfold firstAbove
      dsimp only
      split
      next h =>
          intro hi
          obtain rfl := Option.some.inj hi
          exact hm _ _ (Finset.mem_filter.mp
            (Finset.exists_min_image _ g h).choose_spec.1).2.le
      · simp
  · rintro ⟨⟨hc, hl, hu⟩, hr⟩
    refine ⟨?_, hc⟩
    suffices Monotone f from fun _ _ h => this h
    apply (monotone_iff_forall_covBy f).mpr
    intro x y hxy
    by_cases hx : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hx
      let s := Finset.univ.filter fun j => a j ⋖ y
      have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      have h : s.Nonempty := ⟨i, hi⟩
      exact (hc _ _ ((s.exists_max_image g h).choose_spec.2 i hi)).trans
        (hl y _ (by
                 unfold lastBelow
                 dsimp only
                 split
                 · rfl
                 · contradiction))
    by_cases hy : y ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hy
      let s := Finset.univ.filter fun j => x ⋖ a j
      have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      have h : s.Nonempty := ⟨i, hi⟩
      exact (hu x _ (by
                 unfold firstAbove
                 dsimp only
                 split
                 · rfl
                 · contradiction)).trans
        (hc _ _ ((s.exists_min_image g h).choose_spec.2 i hi))
    exact hr x y ⟨hxy, hx, hy⟩

def windowSum : ℕ := ∑ g : Label A, Nat.card {f : Label X // windows a g f}

theorem count_windows (h : ∀ x y, x ⋖ y → x ∈ Set.range a ∨ y ∈ Set.range a) :
    Nat.card (LinearExtensions X (· ≤ ·)) = windowSum a := by
  unfold windowSum
  rw [count_split _ a]
  refine Finset.sum_congr rfl fun g _ => Nat.card_congr (Equiv.subtypeEquivRight fun f => ?_)
  rw [branch_iff]
  exact and_iff_left fun x y e => ((h x y e.1).elim e.2.1 e.2.2).elim

end Covers


section Forest
variable [PartialOrder X]

/-- Delete incident edges, retaining the old anchors as isolated vertices. -/
def remainder (s : Finset X) : SimpleGraph X where
  Adj x y := x ∉ s ∧ y ∉ s ∧ (x ⋖ y ∨ y ⋖ x)
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => lt_irrefl _ (h.2.2.elim CovBy.lt CovBy.lt)⟩

def inclusion (t : Finset X) : ↥t ↪ X := ⟨Subtype.val, Subtype.val_injective⟩

set_option maxHeartbeats 1200000 in
/-- A smaller colour class covers the forest. This can cost linearly many anchors. -/
theorem feedback_windows (s : Finset X) (h : (remainder s).IsAcyclic) :
    ∃ t : Finset X, s ⊆ t ∧ t.card ≤ s.card + (Fintype.card X - s.card) / 2 ∧
      Nat.card (LinearExtensions X (· ≤ ·)) = windowSum (inclusion t) := by
  obtain ⟨c⟩ := h.colorable_two
  let u := Finset.univ \ s
  let p := fun x => c x = 0
  have total : (u.filter p).card + (u.filter fun x => ¬p x).card =
      Fintype.card X - s.card := by
    rw [Finset.card_filter_add_card_filter_not]
    exact (Finset.card_sdiff_of_subset (Finset.subset_univ s)).trans (by rw [Finset.card_univ])
  have small : ∃ b : Fin 2, (u.filter fun x => c x = b).card ≤
      (Fintype.card X - s.card) / 2 := by
    by_cases h0 : (u.filter p).card ≤ (Fintype.card X - s.card) / 2
    · exact ⟨0, h0⟩
    refine ⟨1, ?_⟩
    have he : (u.filter fun x => c x = 1) = u.filter fun x => ¬p x := by
      apply Finset.filter_congr
      intro x _
      unfold p
      omega
    rw [he]
    omega
  obtain ⟨b, hb⟩ := small
  let t := s ∪ u.filter fun x => c x = b
  have hs : s ⊆ t := Finset.subset_union_left
  refine ⟨t, hs, (Finset.card_union_le _ _).trans (Nat.add_le_add (le_refl _) hb), ?_⟩
  apply count_windows (inclusion t)
  intro x y hxy
  have mem (z : X) (hz : z ∈ t) : z ∈ Set.range (inclusion t) := ⟨⟨z, hz⟩, rfl⟩
  by_cases hx : x ∈ s
  · exact Or.inl (mem x (hs hx))
  by_cases hy : y ∈ s
  · exact Or.inr (mem y (hs hy))
  have ne : c x ≠ c y := c.valid (show (remainder s).Adj x y from ⟨hx, hy, .inl hxy⟩)
  have add (z : X) (hz : z ∉ s) (he : c z = b) : z ∈ t :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩, he⟩)
  by_cases he : c x = b
  · exact Or.inl (mem x (add x hx he))
  exact Or.inr (mem y (add y hy (by omega)))

end Forest

end
end HasseStarForest.AnchorPartition
