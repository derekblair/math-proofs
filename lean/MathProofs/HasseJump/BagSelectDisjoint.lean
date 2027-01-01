import MathProofs.HasseJump.BagSelectCensus

/-! # Selected cuts as a disjoint union

Beyond size `3b` a selected cut keeps at most `b` names outside one
block. Two disjoint blocks cannot both have this property. So the
selected cuts split into the small cuts, counted once, and the cuts
charged to each block separately. This is the identity behind the two
weighted counts of Section 16. The weights are arbitrary, and the
candidate family is arbitrary. The fast implementation of either sum
is separate, and the blocks are only required to be pairwise disjoint.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset Patch

variable {n b : ℕ} {L : Finset (Area n)} {S C C' : Area n}

instance (L : Finset (Area n)) (b : ℕ) (S : Area n) : Decidable (Near L b S) := by
  unfold Near; infer_instance

/-- Blocks with no common name. -/
def Apart (L : Finset (Area n)) : Prop :=
  ∀ ⦃C⦄, C ∈ L → ∀ ⦃C'⦄, C' ∈ L → C ≠ C' → Disjoint C C'

/-- Cuts counted once, whatever the blocks. -/
def Small (b : ℕ) (S : Area n) : Prop := S.card ≤ 3*b

/-- A larger cut charged to the block keeping all but at most `b` names. -/
def Charged (b : ℕ) (C : Area n) (S : Area n) : Prop :=
  3*b < S.card ∧ (S \ C).card ≤ b

instance (b : ℕ) (S : Area n) : Decidable (Small b S) := by
  unfold Small; infer_instance

instance (b : ℕ) (C S : Area n) : Decidable (Charged b C S) := by
  unfold Charged; infer_instance

theorem Near.unique (apart : Apart L) (big : 3*b < S.card)
    (m : C ∈ L) (m' : C' ∈ L) (low : (S \ C).card ≤ b) (low' : (S \ C').card ≤ b) :
    C = C' := by
  by_contra ne
  have d := apart m m' ne
  have sub1 : S ∩ C' ⊆ S \ C := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1,
      fun hc => Finset.disjoint_left.mp d hc (mem_inter.mp hx).2⟩
  have sub2 : S ∩ C ⊆ S \ C' := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1,
      fun hc => Finset.disjoint_left.mp d (mem_inter.mp hx).2 hc⟩
  have sub3 : S \ (C ∪ C') ⊆ S \ C := fun x hx =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
      fun hc => (mem_sdiff.mp hx).2 (mem_union_left _ hc)⟩
  have split : S = (S ∩ C) ∪ (S ∩ C') ∪ (S \ (C ∪ C')) := by
    ext x
    by_cases hs : x ∈ S <;> by_cases hc : x ∈ C <;> by_cases hc' : x ∈ C' <;>
      simp [hs, hc, hc']
  have count : S.card ≤ 3*b := by
    rw [split]
    have h1 := card_union_le ((S ∩ C) ∪ (S ∩ C')) (S \ (C ∪ C'))
    have h2 := card_union_le (S ∩ C) (S ∩ C')
    have c1 := card_le_card sub1
    have c2 := card_le_card sub2
    have c3 := card_le_card sub3
    omega
  omega

theorem near_iff_split (S : Area n) :
    Near L b S ↔ Small b S ∨ ∃ C ∈ L, Charged b C S := by
  unfold Near Small Charged
  constructor
  · rintro (low | ⟨C,m,low⟩)
    · exact Or.inl low
    by_cases big : 3*b < S.card
    · exact Or.inr ⟨C,m,big,low⟩
    · exact Or.inl (by omega)
  · rintro (low | ⟨C,m,big,low⟩)
    · exact Or.inl low
    · exact Or.inr ⟨C,m,low⟩

/-- The candidates selected by size alone. -/
def smalls (F : Finset (Area n)) (b : ℕ) : Finset (Area n) :=
  F.filter fun S => decide (Small b S)

/-- The candidates charged to one block. -/
def charged (F : Finset (Area n)) (b : ℕ) (C : Area n) : Finset (Area n) :=
  F.filter fun S => decide (Charged b C S)

theorem charged_apart (apart : Apart L) (F : Finset (Area n)) :
    ∀ ⦃C⦄, C ∈ L → ∀ ⦃C'⦄, C' ∈ L → C ≠ C' →
      Disjoint (charged F b C) (charged F b C') := by
  intro C m C' m' ne
  apply Finset.disjoint_iff_ne.mpr
  intro S hS T hT same
  rw [same] at hS
  simp only [charged, mem_filter, decide_eq_true_eq] at hS hT
  exact ne (Near.unique apart hS.2.1 m m' hS.2.2 hT.2.2)

theorem smalls_apart (F : Finset (Area n)) (C : Area n) :
    Disjoint (smalls F b) (charged F b C) := by
  apply Finset.disjoint_iff_ne.mpr
  intro S hS T hT same
  rw [same] at hS
  simp only [smalls, charged, mem_filter, decide_eq_true_eq, Small, Charged] at hS hT
  obtain ⟨big, low⟩ := hT.2
  omega

theorem filter_near (F : Finset (Area n)) :
    F.filter (fun S => decide (Near L b S)) =
      smalls F b ∪ L.biUnion (charged F b) := by
  ext S
  simp only [mem_filter, mem_union, mem_biUnion, smalls, charged, decide_eq_true_eq,
    near_iff_split]
  constructor
  · rintro ⟨m, low | ⟨C,hC,big,low⟩⟩
    · exact Or.inl ⟨m, low⟩
    · exact Or.inr ⟨C, hC, m, big, low⟩
  · rintro (⟨m, low⟩ | ⟨C, hC, m, big, low⟩)
    · exact ⟨m, Or.inl low⟩
    · exact ⟨m, Or.inr ⟨C, hC, big, low⟩⟩

theorem sum_filter_near (apart : Apart L) (F : Finset (Area n)) (w : Area n → ℕ) :
    ∑ S ∈ F.filter (fun S => decide (Near L b S)), w S =
      (∑ S ∈ smalls F b, w S) + ∑ C ∈ L, ∑ S ∈ charged F b C, w S := by
  have disj : Disjoint (smalls F b) (L.biUnion (charged F b)) := by
    rw [Finset.disjoint_biUnion_right]
    intro C hC
    exact smalls_apart F C
  have pair : (↑L : Set (Area n)).PairwiseDisjoint (charged F b) :=
    fun C hC C' hC' ne => charged_apart apart F hC hC' ne
  rw [filter_near F, Finset.sum_union disj, Finset.sum_biUnion pair]

theorem card_filter_near (F : Finset (Area n)) :
    (F.filter (fun S => decide (Near L b S))).card ≤
      (smalls F b).card + ∑ C ∈ L, (charged F b C).card := by
  rw [filter_near F]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl Finset.card_biUnion_le)

/-- The census weights, summed over the retained cuts of a prefix. -/
theorem total_split (apart : Apart L) (G : Fin n → Fin n → Bool) (k : ℕ) (U : Area n) :
    total G U (retained G k (nearBit L b) U) =
      total G U (retained G k (fun S => decide (Small b S)) U) +
        ∑ C ∈ L, total G U (retained G k (fun S => decide (Charged b C S)) U) := by
  have key := filter_near (L := L) (b := b) (cuts G U k (n+1))
  have pieces : retained G k (fun S => decide (Small b S)) U = smalls (cuts G U k (n+1)) b ∧
      ∀ C, retained G k (fun S => decide (Charged b C S)) U = charged (cuts G U k (n+1)) b C := by
    refine ⟨?_,fun C => ?_⟩ <;>
      simp only [retained,decide_eq_true_eq,smalls,charged]
  have split : retained G k (nearBit L b) U =
      retained G k (fun S => decide (Small b S)) U ∪
        L.biUnion fun C => retained G k (fun S => decide (Charged b C S)) U := by
    simp only [retained,near_iff,decide_eq_true_eq,pieces.1,pieces.2]
    exact key
  have disj : Disjoint (smalls (cuts G U k (n+1)) b)
      (L.biUnion (charged (cuts G U k (n+1)) b)) := by
    rw [Finset.disjoint_biUnion_right]
    intro C hC
    exact smalls_apart _ C
  have pair : (↑L : Set (Area n)).PairwiseDisjoint (charged (cuts G U k (n+1)) b) :=
    fun C hC C' hC' ne => charged_apart apart _ hC hC' ne
  rw [split]
  simp only [pieces.1,pieces.2,total]
  rw [Finset.sum_union disj,Finset.sum_biUnion pair]

end HasseJump.Frontier.Detour.Select
