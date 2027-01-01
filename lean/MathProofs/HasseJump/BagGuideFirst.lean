import MathProofs.HasseJump.BagGuideSearch

/-! # Enumerating the first guide test

A colouring is determined by the deleted marks Z and the first side A.
The remaining marks form B. Only names of the current set outside all
three classes need be tried in the additional cut. In particular one
must not charge a mark of Z twice when normalizing a witness of First.

The reference enumerator below tries all affordable cuts. The number
of colourings also bounds the number of queries when an algorithm for
one vertex cut replaces the exhaustive inner search.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

variable {n : ℕ} {G : Fin n → Fin n → Bool} {W U Z A B X : Area n} {t : ℕ}

def colours (W : Area n) : Finset (Area n × Area n) :=
  W.powerset.biUnion fun Z => {Z} ×ˢ (W \ Z).powerset

theorem mem_colours : (Z, A) ∈ colours W ↔ Z ⊆ W ∧ A ⊆ W \ Z := by
  simp [colours]

theorem card_colours (W : Area n) : (colours W).card = 3 ^ W.card := by
  rw [colours, card_biUnion]
  · calc
      _ = ∑ Z ∈ W.powerset, (1 : ℕ) ^ Z.card * 2 ^ (W.card - Z.card) := by
        apply sum_congr rfl
        intro Z hz
        simp [card_sdiff_of_subset (mem_powerset.mp hz)]
      _ = _ := sum_pow_mul_eq_add_pow 1 2 W
  · intro Z _ Y _ ne
    refine disjoint_left.mpr fun v h k => ne ?_
    exact (mem_singleton.mp (mem_product.mp h).1).symm.trans
      (mem_singleton.mp (mem_product.mp k).1)

def queries (W : Area n) (t : ℕ) : Finset (Area n × Area n) :=
  (colours W).filter fun c =>
    c.1.card ≤ t ∧ c.2.card ≤ 3*t ∧ (W \ (c.1 ∪ c.2)).card ≤ 3*t

theorem mem_queries : (Z, A) ∈ queries W t ↔
    (Z ⊆ W ∧ A ⊆ W \ Z) ∧ Z.card ≤ t ∧ A.card ≤ 3*t ∧ (W \ (Z ∪ A)).card ≤ 3*t := by
  rw [queries, mem_filter, mem_colours]

theorem queries_le (W : Area n) (t : ℕ) : (queries W t).card ≤ 3 ^ W.card :=
  (card_filter_le _ _).trans_eq (card_colours W)

/-- A query gives all three disjoint classes and the two side bounds. -/
theorem query_split (q : (Z, A) ∈ queries W t) (eq : B = W \ (Z ∪ A)) :
    Z ∪ A ∪ B = W ∧ Disjoint Z A ∧ Disjoint Z B ∧ Disjoint A B ∧
      A.card ≤ 3*t ∧ B.card ≤ 3*t := by
  subst B
  obtain ⟨⟨hz, ha⟩, _, sa, sb⟩ := mem_queries.mp q
  refine ⟨union_sdiff_of_subset (union_subset hz (ha.trans sdiff_subset)), ?_, ?_, ?_, sa, sb⟩
  · exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp (ha k)).2 h
  · exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_union_left _ h)
  exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_union_right _ h)

/-- The cut is off the marks. Charge only the extra names against the remaining budget. -/
def Cuts (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) (Z A X : Area n) : Prop :=
  X ⊆ U \ W ∧ X.card ≤ t - Z.card ∧
    ∀ a ∈ A, ∀ b ∈ W \ (Z ∪ A), ¬ Link (induced G U) (univ \ (Z ∪ X)) a b

theorem Cuts.first (q : (Z, A) ∈ queries W t) (cut : Cuts G U W t Z A X) :
    First (induced G U) W t := by
  obtain ⟨⟨_, ha⟩, sz, _⟩ := mem_queries.mp q
  obtain ⟨eq, za, zb, ab, sa, sb⟩ := query_split q rfl
  obtain ⟨sub, size, sep⟩ := cut
  refine ⟨Z, A, _, X, eq, za, zb, ab, sa, sb, ?_, ?_, ?_, sep⟩
  · exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp (sub k)).2 (mem_sdiff.mp (ha h)).1
  · exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp (sub k)).2 (mem_sdiff.mp h).1
  exact (card_union_le _ _).trans (by omega)

/-- Erasing the redundant deleted marks and names outside U preserves separation. -/
theorem First.normal (f : First (induced G U) W t) :
    ∃ c ∈ queries W t, ∃ X, Cuts G U W t c.1 c.2 X := by
  obtain ⟨Z, A, B, X, eq, za, zb, ab, sa, sb, ax, bx, size, sep⟩ := f
  have hz : Z ⊆ W := by rw [← eq]; exact fun _ h => mem_union_left _ (mem_union_left _ h)
  have ha : A ⊆ W \ Z := by
    intro x h
    rw [← eq]
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ h), disjoint_right.mp za h⟩
  have rest : W \ (Z ∪ A) = B := by
    rw [← eq]
    ext x
    have off : x ∈ B → x ∉ Z ∪ A := fun h k =>
      (mem_union.mp k).elim (disjoint_right.mp zb h) (disjoint_right.mp ab h)
    simp only [mem_sdiff, mem_union] at off ⊢
    tauto
  have sz := (card_le_card (subset_union_left : Z ⊆ Z ∪ X)).trans size
  refine ⟨(Z, A), mem_queries.mpr ⟨⟨hz, ha⟩, sz, sa, by rw [rest]; exact sb⟩,
    (X ∩ U) \ Z, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, off⟩ := mem_sdiff.mp hx
    obtain ⟨xx, xu⟩ := mem_inter.mp m
    refine mem_sdiff.mpr ⟨xu, fun h => ?_⟩
    rw [← eq] at h
    rcases mem_union.mp h with h | h
    · exact (mem_union.mp h).elim off (disjoint_right.mp ax xx)
    exact disjoint_right.mp bx xx h
  · have dis : Disjoint Z ((X ∩ U) \ Z) := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
    have le := (card_le_card (union_subset_union (subset_refl Z)
      (show (X ∩ U) \ Z ⊆ X from sdiff_subset.trans inter_subset_left))).trans size
    rw [card_union_of_disjoint dis] at le
    change ((X ∩ U) \ Z).card ≤ t - Z.card
    omega
  · intro a ma b mb link
    change b ∈ W \ (Z ∪ A) at mb
    rw [rest] at mb
    apply sep a ma b mb
    apply (Link.induced_interior link).mono
    intro z mz
    obtain ⟨allowed, inside⟩ := mem_inter.mp mz
    have off : z ∉ Z ∪ ((X ∩ U) \ Z) := (mem_sdiff.mp allowed).2
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => off ?_⟩
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h, inside⟩,
      fun m => off (mem_union_left _ m)⟩)

/-- Enumerate the extra cuts in layers of increasing cardinality up to the budget. -/
def extras (F : Area n) (k : ℕ) : Finset (Area n) :=
  (range (k+1)).biUnion fun i => F.powersetCard i

theorem mem_extras {k : ℕ} : X ∈ extras U k ↔ X ⊆ U ∧ X.card ≤ k := by
  constructor
  · intro h
    obtain ⟨i, hi, m⟩ := mem_biUnion.mp h
    obtain ⟨sub, card⟩ := mem_powersetCard.mp m
    exact ⟨sub, card ▸ Nat.le_of_lt_succ (mem_range.mp hi)⟩
  rintro ⟨sub, size⟩
  exact mem_biUnion.mpr ⟨X.card, mem_range.mpr (Nat.lt_succ_of_le size),
    mem_powersetCard.mpr ⟨sub, rfl⟩⟩

theorem card_extras (F : Area n) (k : ℕ) :
    (extras F k).card = ∑ i ∈ range (k+1), F.card.choose i := by
  rw [extras, card_biUnion]
  · simp only [card_powersetCard]
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ h m =>
    ne ((mem_powersetCard.mp h).2.symm.trans (mem_powersetCard.mp m).2)

def cutList (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) (Z A : Area n) :=
  (extras (U \ W) (t - Z.card)).filter fun X =>
    ∀ a ∈ A, ∀ b ∈ W \ (Z ∪ A), linkBit (induced G U) (univ \ (Z ∪ X)) a b ≠ true

theorem mem_cutList : X ∈ cutList G U W t Z A ↔ Cuts G U W t Z A X := by
  simp only [cutList, mem_filter, mem_extras, ne_eq, linkBit_iff, Cuts, and_assoc]

def firstSets (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) :=
  (queries W t).biUnion fun c => (cutList G U W t c.1 c.2).image fun X => c.1 ∪ X

theorem firstSets_iff : (firstSets G U W t).Nonempty ↔ First (induced G U) W t := by
  constructor
  · rintro ⟨S, h⟩
    obtain ⟨⟨Z,A⟩, q, m⟩ := mem_biUnion.mp h
    obtain ⟨X, hX, _⟩ := mem_image.mp m
    exact Cuts.first q (mem_cutList.mp hX)
  intro f
  obtain ⟨c, q, X, cut⟩ := f.normal
  exact ⟨_, mem_biUnion.mpr ⟨c, q, mem_image.mpr ⟨X, mem_cutList.mpr cut, rfl⟩⟩⟩

end HasseJump.Frontier.Detour.Guide
