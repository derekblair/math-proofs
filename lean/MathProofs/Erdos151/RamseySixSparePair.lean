import MathProofs.Erdos151.RamseySixSpareCount

/-! A vertex paying at least two units cannot meet all four closed
blanks. At a missed blank the other payments are forced. If two
vertices made them, they would have five common neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.Spare42
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z w : Point}

theorem Data.room (p : Data A L) (big : 2 ≤ spare A L y) :
    (neighborsIn A (closedSet A L) y).card ≤ 2 := by
  have count := links_split (G := A) (U := {y}) (separate A L)
  simp only [links,sum_singleton] at count
  have cap := card_le_card (filter_subset_filter (A.Adj y)
    (subset_univ (triples L ∪ closedSet A L)))
  change (neighborsIn A (triples L ∪ closedSet A L) y).card ≤ (neighborsIn A univ y).card at cap
  have := (p.low (y := y) (by omega)).2
  have := p.sees_four (y := y) (by omega)
  omega

/-- A neighborhood missing a payment of two can collect two units
only by receiving every other payment. -/
theorem Data.force (p : Data A L) (big : 2 ≤ spare A L y) (no : ¬ A.Adj x y)
    (need : 2 ≤ ∑ u ∈ neighborsIn A univ x, spare A L u) :
    spare A L y = 2 ∧ ∀ z ≠ y, 0 < spare A L z → A.Adj x z := by
  let N := neighborsIn A univ x
  have out : y ∉ N := fun m => no (mem_neighbors.mp m).2
  have b := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert y N))
  rw [sum_insert out,p.seven.budget] at b
  change 2 ≤ ∑ u ∈ N, spare A L u at need
  refine ⟨by omega,?_⟩
  intro z ne pay
  by_contra miss
  have absent : z ∉ insert y N := fun m => miss (mem_neighbors.mp ((mem_insert.mp m).resolve_left ne)).2
  have cap := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert z (insert y N)))
  rw [sum_insert absent,sum_insert out,p.seven.budget] at cap
  omega

theorem Data.shared (p : Data A L) (big : 2 ≤ spare A L y)
    (zy : z ≠ y) (j : 0 < spare A L z) (wy : w ≠ y) (k : 0 < spare A L w) :
    neighborsIn A (triples L) z ⊆ neighborsIn A (triples L) w := by
  intro a m
  obtain ⟨i,e⟩ := mem_neighbors.mp m
  refine mem_neighbors.mpr ⟨i,?_⟩
  have need := spare_row p.seven.rows p.seven.edge a
  rw [mem_triple.mp i] at need
  have := triple_limit p.base a i
  by_cases miss : ¬ A.Adj a y
  · exact ((p.force big miss (by omega)).2 w wy k).symm
  by_contra no
  obtain ⟨b,_,edge,paid⟩ := p.partner k i no
  have sub : ({z,y} : Finset Point) ⊆ neighborsIn A univ a :=
    pair_inside (mem_neighbors.mpr ⟨mem_univ _,e.symm⟩) (mem_neighbors.mpr ⟨mem_univ _,not_not.mp miss⟩)
  have dis : Disjoint ({z,y} : Finset Point) (neighborsIn A univ b) :=
    disjoint_left.mpr fun v l r => p.base.thin.tf (mem_univ _) (mem_univ _) (mem_univ v)
      edge (mem_neighbors.mp (sub l)).2 (mem_neighbors.mp r).2
  have cap := sum_le_sum_of_subset (f := spare A L)
    (subset_univ ({z,y} ∪ neighborsIn A univ b))
  rw [sum_union dis,sum_pair zy,paid,p.seven.budget] at cap
  omega

theorem Data.pair (p : Data A L) : ∃ y z, y ≠ z ∧ spare A L y = 2 ∧ spare A L z = 2 := by
  obtain ⟨y,big⟩ := p.large
  obtain ⟨x,i,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (neighborsIn A (closedSet A L) y).card < (closedSet A L).card by
      have := p.room big; have := p.four; omega)
  have miss : ¬ A.Adj x y := fun e => out (mem_neighbors.mpr ⟨i,e.symm⟩)
  have need := p.need i
  obtain ⟨two,all⟩ := p.force big miss need
  obtain ⟨z,u,j⟩ : ∃ z ∈ neighborsIn A univ x, 0 < spare A L z := by
    by_contra! no
    have zero := sum_eq_zero (s := neighborsIn A univ x) (f := spare A L)
      fun a m => Nat.eq_zero_of_le_zero (no a m)
    omega
  have zy : z ≠ y := fun eq => miss (eq ▸ (mem_neighbors.mp u).2)
  have unique (w) (wy : w ≠ y) (k : 0 < spare A L w) : w = z := by
    by_contra ne
    have sub : insert x (neighborsIn A (triples L) z) ⊆ label A univ z w := by
      intro a m
      rcases mem_insert.mp m with rfl|v
      · exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp u).2.symm,(all w wy k).symm⟩
      exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp v).2,
        (mem_neighbors.mp (p.shared big zy j wy k v)).2⟩
    have zero : (L x).card = 0 := (mem_filter.mp (mem_sdiff.mp i).1).2
    have absent : x ∉ neighborsIn A (triples L) z := fun m => by
      have := mem_triple.mp (mem_neighbors.mp m).1; omega
    have count := card_le_card sub
    rw [card_insert_of_notMem absent] at count
    have := p.sees_four j
    have small {v} (pay : 0 < spare A L v) : (neighborsIn A univ v).card ≤ 7 :=
      by have := (p.low pay).2; omega
    have := LowPairs.common p.base.thin ne.symm (small j) (small k) (by decide)
    omega
  have total : (∑ w ∈ ({z,y} : Finset Point), spare A L w) = ∑ w, spare A L w := by
    apply sum_subset (subset_univ _)
    intro w _ absent
    by_contra pos
    have wy : w ≠ y := fun eq => absent (mem_insert_of_mem (mem_singleton.mpr eq))
    exact absent (mem_insert.mpr (.inl (unique w wy (Nat.pos_of_ne_zero pos))))
  rw [sum_pair zy,p.seven.budget] at total
  exact ⟨y,z,zy.symm,two,by omega⟩

end Erdos151.MarkSums.SixBlanks.Spare42
