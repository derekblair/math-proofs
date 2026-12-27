import MathProofs.Erdos151.RamseyDoubleBlocks

/-! If the omitted vertex is a triple it belongs to neither of
the two blocks. The other six places split three and three. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}


theorem on_block {K : Label} (three : K.card = 3) (i : x ∈ triples L)
    (s : OnSide (L x) K) : x ∈ block L K := by
  apply mem_block.mpr
  rcases s with a|b
  · exact .inl (eq_of_subset_of_card_le a (by rw [three,mem_triple.mp i] <;> omega))
  exact .inr (eq_of_subset_of_card_le b (by rw [other_three three,mem_triple.mp i] <;> omega))

set_option synthInstance.maxSize 2048 in
theorem FourDoubles.sizes {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true) {a b : Point}
    (p : FourDoubles A L) (i : x ∈ triples L) (c : Center A L a) (f : Center A L b)
    (diff : b ∉ block L (L a)) (cover : ∀ z ≠ x, OnSide (L z) (L a) ∨ OnSide (L z) (L b)) :
    x ∉ block L (L a) ∪ block L (L b) ∧
    (block L (L a)).card = 3 ∧ (block L (L b)).card = 3 := by
  have k := mem_triple.mp c.mem
  have j := mem_triple.mp f.mem
  have sub := union_subset (block_sub (L := L) k) (block_sub j)
  have out : x ∉ block L (L a) ∪ block L (L b) := by
    intro m
    have side : SideCover L (L a) (L b) := by
      intro z
      by_cases e : z = x
      · subst z; exact (mem_union.mp m).imp side_of_block side_of_block
      exact cover z e
    have full := Subset.antisymm sub (fun z u =>
      mem_union.mpr ((side z).imp (on_block k u) (on_block j u)))
    exact seven_cover ok p.size c.mem f.mem diff full side
  have le := card_le_card (insert_subset i sub)
  rw [card_insert_of_notMem out,card_union_of_disjoint (block_disjoint diff),p.size] at le
  have := block_degree p.rows c.mem
  have := block_degree p.rows f.mem
  have := c.deg
  have := f.deg
  exact ⟨out,by omega,by omega⟩

def under (L : Point → Label) (K : Label) := (twice L).filter fun z => L z ⊆ K

theorem FourDoubles.under_center (p : FourDoubles A L) (c : Center A L x)
    (size : (block L (L x)).card = 3) : 3 ≤ (under L (L x)).card := by
  have k := mem_triple.mp c.mem
  have := c.deg
  obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp (show 1 < (neighborsIn A (triples L) x).card by omega)
  have opp := opposite_class p.rows k (x := x) (mem_cls.mpr rfl)
  have := card_le_card opp
  rw [block_size] at size
  have one (z) (u : z ∈ neighborsIn A (triples L) x) :
      (neighborsIn A (triples L) z).card = 1 := by
    have sub := opposite_class p.rows (other_three k) (opp u)
    rw [other_other] at sub
    have := card_le_card sub
    have := card_pos.mpr (show (neighborsIn A (triples L) z).Nonempty from
      ⟨x,mem_neighbors.mpr ⟨c.mem,(mem_neighbors.mp u).2.symm⟩⟩)
    omega
  have inside (z) (u : z ∈ neighborsIn A (triples L) x) :
      neighborsIn A (twice L) z ⊆ under L (L x) := by
    intro w v
    have sub := near_triple p.rows (mem_neighbors.mp v).2
    rw [mem_cls.mp (opp u),other_other] at sub
    exact mem_filter.mpr ⟨(mem_neighbors.mp v).1,sub⟩
  exact (p.joint (mem_neighbors.mp i).1 (mem_neighbors.mp j).1 ne (one a i) (one b j)
    c.mem (mem_neighbors.mp i).2 (mem_neighbors.mp j).2).trans
      (card_le_card (union_subset (inside a i) (inside b j)))

end Erdos151.MarkSums.TripleBlocks
