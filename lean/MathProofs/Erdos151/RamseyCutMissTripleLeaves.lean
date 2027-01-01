import MathProofs.Erdos151.RamseyMissCenters
import MathProofs.Erdos151.RamseySevenCuts

/-! Two centers in distinct blocks leave a block of size three.
Its two leaves each need two spare units. With at least three
doubles only one double can supply that much by itself. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a d f : Point}

theorem Seven127.cut_small_center (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (floor : 40 ≤ ∑ z, (L z).card) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    ∃ a, Center A L a ∧ (block L (L a)).card = 3 := by
  obtain ⟨u,v,c,e,diff,_⟩ := p.centers many floor big miss
  have inc := union_subset (block_sub (L := L) (mem_triple.mp c.mem))
    (block_sub (L := L) (mem_triple.mp e.mem))
  have total := card_le_card inc
  rw [card_union_of_disjoint (block_disjoint diff),p.size] at total
  have := c.deg
  have := e.deg
  have := block_degree p.rows c.mem
  have := block_degree p.rows e.mem
  by_cases small : (block L (L u)).card = 3
  · exact ⟨u,c,small⟩
  exact ⟨v,e,by omega⟩

theorem Center.cut_leaves (c : Center A L a) (h : Rows A L)
    (size : (block L (L a)).card = 3) :
    ∃ y ∈ triples L, ∃ z ∈ triples L, y ≠ z ∧ A.Adj a y ∧ A.Adj a z ∧
      (neighborsIn A (triples L) y).card = 1 ∧ (neighborsIn A (triples L) z).card = 1 := by
  have k := mem_triple.mp c.mem
  have many := c.deg
  obtain ⟨y,i,z,j,ne⟩ := one_lt_card.mp
    (show 1 < (neighborsIn A (triples L) a).card by omega)
  have opp := opposite_class h k (x := a) (mem_cls.mpr rfl)
  have := card_le_card opp
  rw [block_size] at size
  have one (v) (m : v ∈ neighborsIn A (triples L) a) :
      (neighborsIn A (triples L) v).card = 1 := by
    have sub := opposite_class h (other_three k) (opp m)
    rw [other_other] at sub
    have := card_le_card sub
    have := card_pos.mpr (show (neighborsIn A (triples L) v).Nonempty from
      ⟨a,mem_neighbors.mpr ⟨c.mem,(mem_neighbors.mp m).2.symm⟩⟩)
    omega
  exact ⟨y,(mem_neighbors.mp i).1,z,(mem_neighbors.mp j).1,ne,
    (mem_neighbors.mp i).2,(mem_neighbors.mp j).2,one y i,one z j⟩

theorem Seven127.cut_double_cap (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (i : d ∈ twice L) : spare A L d ≤ 2 := by
  have lower := sum_le_sum (s := (twice L).erase d) fun v j =>
    double_spare p.rows (show (L v).card = 2 from (mem_filter.mp (mem_erase.mp j).2).2)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem i] at lower
  have upper := sum_le_sum_of_subset (f := spare A L) (subset_univ (twice L))
  rw [← add_sum_erase _ _ i,p.budget] at upper
  omega

theorem Seven127.cut_unique (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (u : 2 ≤ spare A L d) (v : 2 ≤ spare A L f) : d = f := by
  by_contra ne
  obtain ⟨r,i,j⟩ := exists_mem_notMem_of_card_lt_card
    (show ({d,f} : Finset Point).card < (twice L).card by
      rw [card_pair_eq_two_iff.mpr ne]; omega)
  have := double_spare p.rows (show (L r).card = 2 from (mem_filter.mp i).2)
  have upper := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert r {d,f}))
  rw [sum_insert j,sum_pair ne,p.budget] at upper
  omega

end Erdos151.MarkSums.TripleBlocks
