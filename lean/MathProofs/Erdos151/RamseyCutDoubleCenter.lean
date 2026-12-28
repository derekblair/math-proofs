import MathProofs.Erdos151.RamseyCutMissTriple

/-! A double missing every triple spends one unit itself.
Another missed vertex would have to share all remaining
payments with it across an edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

structure CutDouble (A : SimpleGraph Point) (L : Point → Label) (x : Point) : Prop where
  data : Seven127 A L
  two : (L x).card = 2
  miss : ¬ (neighborsIn A (triples L) x).Nonempty

namespace CutDouble

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

theorem away (q : CutDouble A L x) (i : y ∈ triples L) : x ≠ y ∧ ¬ A.Adj x y := by
  have := q.two
  have := mem_triple.mp i
  exact ⟨by rintro rfl; omega,fun e => q.miss ⟨y,mem_neighbors.mpr ⟨i,e⟩⟩⟩

theorem one (q : CutDouble A L x) : spare A L x = 1 := by
  have := q.two
  have := (q.data.exhaust q.two.ge q.miss).1
  omega

theorem six (q : CutDouble A L x) (i : y ∈ triples L) :
    (neighborsIn A univ y).card = 6 :=
  CutMissTriple.six q.data q.two.ge q.miss i

theorem rest (q : CutDouble A L x) (ne : x ≠ y) (low : spare A L y ≤ 2) :
    ∃ w ∈ (univ : Finset Point) \ {x,y}, 0 < spare A L w := by
  have sum := sum_sdiff (f := spare A L) (subset_univ {x,y})
  rw [sum_pair ne,q.one,q.data.budget] at sum
  by_contra! no
  rw [sum_eq_zero fun w m => Nat.eq_zero_of_le_zero (no w m)] at sum
  omega

theorem center (q : CutDouble A L x) (many : 2 ≤ (twice L).card)
    (floor : 40 ≤ ∑ z, (L z).card) :
    ∃ a, Center A L a ∧ (block L (L a)).card = 3 := by
  have p := q.data
  have hit (z) (hi : 2 ≤ (L z).card) (ne : x ≠ z) :
      ∃ w ∈ neighborsIn A (triples L) z, w ≠ x := by
    have pos : (neighborsIn A (triples L) z).Nonempty := by
      by_contra no
      obtain ⟨own,all⟩ := p.exhaust hi no
      obtain ⟨w,j,pay⟩ := q.rest ne (by omega)
      have out := (mem_sdiff.mp j).2
      simp only [mem_insert,mem_singleton,not_or] at out
      exact p.rows.thin.tf (mem_univ x) (mem_univ z) (mem_univ w)
        (all x ne (double_spare p.rows q.two)).symm
        ((p.exhaust q.two.ge q.miss).2 w out.1 pay) (all w out.2 pay)
    obtain ⟨w,j⟩ := pos
    exact ⟨w,j,(q.away (mem_neighbors.mp j).1).1.symm⟩
  obtain ⟨u,v,c,e,diff,_⟩ := centers_of_miss p.rows p.size p.small many
    (p.missed_double q.two q.miss) floor hit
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

end CutDouble
end Erdos151.MarkSums.TripleBlocks
