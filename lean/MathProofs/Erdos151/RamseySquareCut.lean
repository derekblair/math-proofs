import MathProofs.Erdos151.RamseyDoubleSquare

/-! At most three exclusive entries lie outside the four-cycle.
They add at most three edges into it and two more among themselves. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b : Point}

variable {r s : Fin 6}

theorem square_mass (h : Thin A univ 8) {B R : Finset Point}
    (inc : B ⊆ R) (size : B.card = 4) (few : R.card ≤ 7)
    (one : ∀ z ∉ B, (neighborsIn A B z).card ≤ 1) :
    mass A R ≤ 18 ∧ mass A R ≤ 4 + 2*R.card := by
  have outside : (R \ B).card ≤ 3 := by rw [card_sdiff_of_subset inc,size]; omega
  have cross := sum_le_sum (s := R \ B) fun z i => one z (mem_sdiff.mp i).2
  rw [sum_const,smul_eq_mul,mul_one] at cross
  change links A (R \ B) B ≤ (R \ B).card at cross
  have bound : 2 * mass A (R \ B) ≤ 9 :=
    (LowPairs.mass_bound h.tf (R \ B)).trans (Nat.pow_le_pow_left outside 2)
  have inner := LowPairs.mass_bound h.tf B
  rw [size] at inner
  change 2 * mass A B ≤ 16 at inner
  have total := links_join (G := A) (show Disjoint (R \ B) B from sdiff_disjoint)
  rw [sdiff_union_of_subset inc] at total
  have := card_sdiff_add_card_eq_card inc
  omega

theorem MissedPair.crossed_mass (p : MissedPair A L x a b)
    (same : ∀ d ∈ twice L, d ≠ x → L d = {r,s})
    (cross : ¬ OnSide {r,s} (L b))
    (many : 4 ≤ (row L r ∩ row L s).card)
    (short : (row L r).card ≤ 7) :
    mass A (row L r ∪ row L s) ≤ 18 ∧
    mass A (row L r ∪ row L s) + 4 ≤ 2*(row L r ∪ row L s).card := by
  let U := row L r ∪ row L s
  let C := row L r ∩ row L s
  let B := block L (L b)
  have h := p.data.rows
  have inc : B ⊆ U \ C := by
    intro y i
    have split : ¬ OnSide {r,s} (L y) := by
      intro side
      apply cross
      rcases mem_block.mp i with e|e
      · rwa [e] at side
      rw [e] at side
      simpa only [other_other] using side.flip
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · by_contra miss
      apply split
      right
      intro z j
      apply mem_other.mpr
      intro m
      apply miss
      rcases mem_insert.mp j with e|e
      · rw [e] at m
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,m⟩)
      rw [mem_singleton.mp e] at m
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,m⟩)
    intro both
    obtain ⟨u,v⟩ := mem_inter.mp both
    exact split (Or.inl (insert_subset (mem_filter.mp u).2
      (singleton_subset_iff.mpr (mem_filter.mp v).2)))
  have sub : C ⊆ U := fun _ i => mem_union_left _ (mem_inter.mp i).1
  have few : (U \ C).card ≤ 7 := by
    have := h.thin.cap _ (subset_univ _) (h.row_ind s)
    have := card_union_add_card_inter (row L r) (row L s)
    rw [card_sdiff_of_subset sub]
    unfold U C
    omega
  have low (z) (i : z ∈ B) := p.data.low (block_sub (mem_triple.mp p.second.mem) i)
  rw [exclusive_mass h]
  obtain ⟨upper,bound⟩ := square_mass h.thin inc p.four few
    (fun _ out => four_exterior h.thin p.four low (p.square same cross) out)
  rw [card_sdiff_of_subset sub] at bound
  unfold U C at bound
  exact ⟨upper,by omega⟩

end Erdos151.MarkSums.TripleBlocks
