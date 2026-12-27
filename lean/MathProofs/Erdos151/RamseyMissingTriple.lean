import MathProofs.Erdos151.RamseyForkDoubles

/-! A positive vertex missing the triples sees every other double.
If the vertex is a triple it sees all four, and each of those must
also see another triple. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

theorem FourDoubles.all_others (p : FourDoubles A L) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) (j : y ∈ twice L)
    (ne : x ≠ y) : A.Adj x y := by
  have need := p.need x
  rw [not_nonempty_iff_eq_empty.mp miss,card_empty] at need
  have sub : neighborsIn A (twice L) x ⊆ twice L := filter_subset _ _
  have four := p.four
  by_contra no
  have out : y ∉ neighborsIn A (twice L) x := fun i => no (mem_neighbors.mp i).2
  have inc := insert_subset j sub
  have bound := card_le_card inc
  rw [card_insert_of_notMem out] at bound
  have two : x ∈ twice L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have extra : x ∉ insert y (neighborsIn A (twice L) x) := by
    intro u
    exact (mem_neighbors.mp ((mem_insert.mp u).resolve_left ne)).2.ne rfl
  have := card_le_card (insert_subset two inc)
  rw [card_insert_of_notMem extra,card_insert_of_notMem out] at this
  omega

theorem unique_miss (h : Rows A L) (small : ∀ z, (L z).card ≤ 3)
    (all : ∀ {v w}, 2 ≤ (L v).card → ¬ (neighborsIn A (triples L) v).Nonempty → w ∈ twice L →
      v ≠ w → A.Adj v w) (many : 3 ≤ (twice L).card) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty)
    (large : 2 ≤ (L y).card) (no : ¬ (neighborsIn A (triples L) y).Nonempty) : x = y := by
  by_contra ne
  have common : twice L \ {x,y} ⊆ label A univ x y := by
    intro z u
    obtain ⟨j,out⟩ := mem_sdiff.mp u
    simp only [mem_insert,mem_singleton,not_or] at out
    exact mem_label.mpr ⟨mem_univ _,all big miss j out.1.symm,
      all large no j out.2.symm⟩
  have both : ¬ A.Adj x y := by
    intro e
    have small : ¬ twice L ⊆ {x,y} := by
      intro sub
      have n := card_le_card sub
      rw [card_pair_eq_two_iff.mpr ne] at n
      omega
    obtain ⟨z,u,v⟩ := not_subset.mp small
    obtain ⟨i,a,b⟩ := mem_label.mp (common (mem_sdiff.mpr ⟨u,v⟩))
    exact h.thin.tf (mem_univ _) (mem_univ _) i e a b
  have i : x ∈ triples L := by
    have n : (L x).card ≠ 2 := fun t => both (all large no
      (mem_filter.mpr ⟨mem_univ _,t⟩) ne.symm).symm
    exact mem_triple.mpr (by have := small x; omega)
  have j : y ∈ triples L := by
    have n : (L y).card ≠ 2 := fun t => both (all big miss
      (mem_filter.mpr ⟨mem_univ _,t⟩) ne)
    exact mem_triple.mpr (by have := small y; omega)
  have sub : twice L ⊆ label A univ x y := by
    intro z u
    have two : (L z).card = 2 := (mem_filter.mp u).2
    apply common
    refine mem_sdiff.mpr ⟨u,?_⟩
    intro t
    simp only [mem_insert,mem_singleton] at t
    rcases t with rfl|rfl
    · have := mem_triple.mp i; omega
    have := mem_triple.mp j; omega
  have low (z) (u : z ∈ triples L) : (neighborsIn A univ z).card ≤ 6 := by
    have := h.degree z
    have := mem_triple.mp u
    omega
  have := LowPairs.common h.thin ne (low x i) (low y j) (by omega)
  have := card_le_card sub
  omega

theorem FourDoubles.unique (p : FourDoubles A L) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty)
    (large : 2 ≤ (L y).card) (no : ¬ (neighborsIn A (triples L) y).Nonempty) : x = y := by
  exact unique_miss p.rows p.small (fun h m j n => p.all_others h m j n)
    (by rw [p.four]; omega) big miss large no

theorem FourDoubles.another (p : FourDoubles A L) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty)
    (large : 2 ≤ (L y).card) (ne : x ≠ y) :
    ∃ z ∈ neighborsIn A (triples L) y, z ≠ x := by
  by_contra! all
  have hit : (neighborsIn A (triples L) y).Nonempty := by
    by_contra no
    exact ne (p.unique big miss large no)
  obtain ⟨z,i⟩ := hit
  have e := (mem_neighbors.mp i).2
  rw [all z i] at e
  have sub : neighborsIn A (triples L) y ⊆ {x} := fun w j => mem_singleton.mpr (all w j)
  have empty : neighborsIn A (twice L) y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w j
    obtain ⟨d,a⟩ := mem_neighbors.mp j
    have three := mem_triple.mp (mem_neighbors.mp i).1
    rw [all z i] at three
    have diff : x ≠ w := by
      intro eq
      have two : (L w).card = 2 := (mem_filter.mp d).2
      rw [eq] at three
      omega
    exact p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) e a
      (p.all_others big miss d diff)
  have := card_le_card sub
  rw [card_singleton] at this
  have need := p.need y
  rw [empty,card_empty] at need
  omega

end Erdos151.MarkSums.TripleBlocks
