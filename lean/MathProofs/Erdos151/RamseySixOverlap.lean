import MathProofs.Erdos151.RamseySixDiagonal

/-! Two doubles reaching across the large cells must miss all common
fits. Four neighbors apiece then leave room for only two common fits. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Tight

theorem Grid.high_overlap (g : Grid L K J) (p : Tight A L)
    (high : 47 ≤ ∑ z, (L z).card) :
    (fit L K ∩ fit L J).card ≤ 2 ∧ 2 ≤ (outerD L K J).card := by
  obtain ⟨x,d,_⟩ := g.escape_pair p ∅ (by rw [card_empty]; omega)
  obtain ⟨i,l,a⟩ := g.out p d
  have two := mem_two.mp (mem_sdiff.mp i).1
  obtain ⟨y,e,diff⟩ := g.escape_pair p (L x) (by omega)
  obtain ⟨j,r,b⟩ := g.out p e
  have ne : x ≠ y := by rintro rfl; exact diff (Subset.refl _)
  refine ⟨?_,one_lt_card.mpr ⟨x,i,y,j,ne⟩⟩
  let B := fit L K ∩ fit L J
  let S := twice L \ B
  have sub : B ⊆ twice L := fun _ m => (mem_filter.mp (mem_inter.mp m).1).1
  have eq : S.card + B.card = 8 := (card_sdiff_add_card_eq_card sub).trans p.eight
  have u : neighborsIn A (twice L) x ⊆ S :=
    fun _ h => mem_sdiff.mpr ⟨(mem_neighbors.mp h).1,disjoint_left.mp a h⟩
  have v : neighborsIn A (twice L) y ⊆ S :=
    fun _ h => mem_sdiff.mpr ⟨(mem_neighbors.mp h).1,disjoint_left.mp b h⟩
  change B.card ≤ 2
  by_cases h : A.Adj x y
  · have sep : Disjoint (neighborsIn A (twice L) x) (neighborsIn A (twice L) y) :=
      disjoint_left.mpr fun z m n => p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ z)
        h (mem_neighbors.mp m).2 (mem_neighbors.mp n).2
    have t := card_le_card (union_subset u v)
    rw [card_union_of_disjoint sep] at t
    omega
  have inside {z} (m : z ∈ outerD L K J) : z ∈ S :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun w =>
      (mem_sdiff.mp m).2 (mem_union_left _ (mem_inter.mp w).1)⟩
  have out : y ∉ neighborsIn A (twice L) x := fun m => h (mem_neighbors.mp m).2
  have self : x ∉ insert y (neighborsIn A (twice L) x) := fun m =>
    (mem_insert.mp m).elim ne (fun w => (mem_neighbors.mp w).2.ne rfl)
  have t := card_le_card (insert_subset (inside i) (insert_subset (inside j) u))
  rw [card_insert_of_notMem self,card_insert_of_notMem out] at t
  omega

theorem Grid.bound (g : Grid L K J) (p : Tight A L) :
    (fit L K).card + (fit L J).card ≤ 9 ∧
    (9 ≤ (fit L K).card + (fit L J).card →
      (∑ z, (L z).card) = 46 ∧ (outerD L K J).card = 1 ∧ (fit L K ∩ fit L J).card = 2) := by
  have sub : fit L K ∪ fit L J ⊆ twice L := union_subset (filter_subset _ _) (filter_subset _ _)
  have eq : (outerD L K J).card + (fit L K ∪ fit L J).card = 8 :=
    (card_sdiff_add_card_eq_card sub).trans p.eight
  have := card_union_add_card_inter (fit L K) (fit L J)
  have := p.low_sum
  by_cases high : 47 ≤ ∑ z, (L z).card
  · obtain ⟨l,r⟩ := g.high_overlap p high
    omega
  have := g.low_overlap p (by omega)
  obtain ⟨x,d,_⟩ := g.escape_pair p ∅ (by rw [card_empty]; omega)
  have := card_pos.mpr (show (outerD L K J).Nonempty from ⟨x,(g.out p d).1⟩)
  omega

end Tight

end Erdos151.MarkSums.HighSix
