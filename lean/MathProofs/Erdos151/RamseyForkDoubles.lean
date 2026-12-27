import MathProofs.Erdos151.RamseyEdgeDoubles

/-! An isolated edge would force all positive vertices to meet
the triples. The resulting path requires three double labels
inside one side, contradicting the split on the edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}


theorem FourDoubles.not_fork (p : FourDoubles A L) (f : Fork A L x) : False := by
  obtain ⟨a,i,b,j,e⟩ := f.isolated_edge
  obtain ⟨_,cap⟩ := p.edge (mem_sdiff.mp i).1 (mem_sdiff.mp j).1 e
    (f.partner i).1 (f.partner j).1
  obtain ⟨u,m,v,n,ne⟩ := one_lt_card.mp (show 1 < (neighborsIn A (triples L) x).card by
    rw [f.degree]; omega)
  have big := p.joint (mem_neighbors.mp m).1 (mem_neighbors.mp n).1 ne (f.leaf m) (f.leaf n)
    f.center (mem_neighbors.mp m).2 (mem_neighbors.mp n).2
  have inside (w) (t : w ∈ neighborsIn A (triples L) x) (z)
      (s : z ∈ neighborsIn A (twice L) w) : L z ⊆ L x := by
    have sub := near_triple p.rows (mem_neighbors.mp s).2
    rw [f.sides.2.2] at t
    rwa [mem_cls.mp t,other_other] at sub
  have low := cap (neighborsIn A (twice L) u ∪ neighborsIn A (twice L) v)
    (union_subset (filter_subset _ _) (filter_subset _ _)) (L x) (mem_triple.mp f.center)
    (fun z s => (mem_union.mp s).elim (inside u m z) (inside v n z))
  omega

set_option synthInstance.maxSize 2048 in
theorem FourDoubles.no_edge {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (p : FourDoubles g.graph L) (floor : 39 ≤ ∑ z, (L z).card)
    (i : x ∈ triples L) (j : y ∈ triples L) (e : g.graph.Adj x y)
    (l : (neighborsIn g.graph (triples L) x).card = 1)
    (r : (neighborsIn g.graph (triples L) y).card = 1) : False := by
  obtain ⟨full,cap⟩ := p.edge i j e l r
  have hit (z) (large : 2 ≤ (L z).card) : (neighborsIn g.graph (triples L) z).Nonempty := by
    by_cases two : (L z).card = 2
    · have u : z ∈ twice L := mem_filter.mpr ⟨mem_univ _,two⟩
      rw [full] at u
      rcases mem_union.mp u with a|a
      · exact ⟨x,mem_neighbors.mpr ⟨i,(mem_neighbors.mp a).2.symm⟩⟩
      exact ⟨y,mem_neighbors.mpr ⟨j,(mem_neighbors.mp a).2.symm⟩⟩
    have three : (L z).card = 3 := by have := p.small z; omega
    have := cap (neighborsIn g.graph (twice L) z) (filter_subset _ _) _ (other_three three)
      (fun _ u => near_triple p.rows (mem_neighbors.mp u).2)
    have := p.need z
    exact card_pos.mp (by omega)
  obtain ⟨_,f⟩ := (split_seven ok g p.size floor hit).fork
  exact p.not_fork f

end Erdos151.MarkSums.TripleBlocks
