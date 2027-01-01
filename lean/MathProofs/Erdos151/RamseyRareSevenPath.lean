import MathProofs.Erdos151.RamseyCutDoubleLeaves

/-! A missing positive vertex leaves two populated center blocks
even when there is at most one double. One block has just three
vertices, giving two leaves adjacent to the same center. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.RareSeven
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem path (p : Seven127 A L) (floor : 40 ≤ ∑ z, (L z).card) (no : NoPair A L)
    (hit : ∀ y ∈ triples L, y ≠ x → (neighborsIn A (triples L) y).Nonempty)
    (double : ∀ d, (L d).card = 2 → d ≠ x → ∃ y ∈ neighborsIn A (triples L) d, y ≠ x) :
    ∃ a, Center A L a ∧ (block L (L a)).card = 3 := by
  obtain ⟨y,i,ne⟩ := exists_mem_ne (show 1 < (triples L).card by rw [p.size]; decide) x
  obtain ⟨a,c,_⟩ := near_center p.rows no i (hit y i ne)
  have out : ∃ z ∈ triples L, z ≠ x ∧ z ∉ block L (L a) := by
    by_contra! all
    have side (z) (m : z ∉ ({x} : Finset Point)) : OnSide (L z) (L a) := by
      have zx : z ≠ x := fun e => m (mem_singleton.mpr e)
      by_cases low : (L z).card ≤ 1
      · exact side_small _ low
      by_cases two : (L z).card = 2
      · obtain ⟨w,j,diff⟩ := double z two zx
        exact side_opposite p.rows (mem_neighbors.mp j).2 (all w (mem_neighbors.mp j).1 diff)
      exact side_of_block (all z (mem_triple.mpr (by have := p.small z; omega)) zx)
    have := one_partition p.rows (mem_triple.mp c.mem) {x} side
    rw [sum_singleton] at this
    have := p.small x
    omega
  obtain ⟨z,j,zx,away⟩ := out
  obtain ⟨b,f,m⟩ := near_center p.rows no j (hit z j zx)
  have diff : b ∉ block L (L a) := by
    intro k
    rcases mem_block.mp k with e|e
    · rw [e] at m
      exact away m
    rw [e,block_other] at m
    exact away m
  have total := card_le_card (union_subset
    (block_sub (L := L) (mem_triple.mp c.mem)) (block_sub (mem_triple.mp f.mem)))
  rw [card_union_of_disjoint (block_disjoint diff),p.size] at total
  have := c.deg
  have := f.deg
  have := block_degree p.rows c.mem
  have := block_degree p.rows f.mem
  by_cases small : (block L (L a)).card = 3
  · exact ⟨a,c,small⟩
  exact ⟨b,f,by omega⟩

theorem double_path (q : CutDouble A L x) (floor : 40 ≤ ∑ z, (L z).card) :
    ∃ a, Center A L a ∧ (block L (L a)).card = 3 := by
  by_cases many : 2 ≤ (twice L).card
  · exact q.center many floor
  have p := q.data
  refine path (x := x) p floor (p.missed_double q.two q.miss) ?_ ?_
  · intro y j _
    have out : x ∉ neighborsIn A univ y := fun m => (q.away j).2 (mem_neighbors.mp m).2.symm
    have upper := sum_le_sum_of_subset (f := spare A L)
      (subset_univ (insert x (neighborsIn A univ y)))
    rw [sum_insert out,q.one,p.budget] at upper
    have need := spare_row p.rows p.edge y
    rw [mem_triple.mp j] at need
    exact card_pos.mp (by omega)
  intro d two ne
  exact (ne (card_le_one_iff.mp (show (twice L).card ≤ 1 by omega)
    (mem_filter.mpr ⟨mem_univ _,two⟩) (mem_filter.mpr ⟨mem_univ _,q.two⟩))).elim

end Erdos151.MarkSums.TripleBlocks.RareSeven
