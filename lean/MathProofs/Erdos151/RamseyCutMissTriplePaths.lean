import MathProofs.Erdos151.RamseyCutMissTripleCap

/-! Both doubles meet x and have overlapping labels. An isolated
edge would have to send them to the same endpoint. The common
neighbor bound rules this out and also excludes a second isolate. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.CutMissTriple
open Frozen

structure Two (A : SimpleGraph Point) (L : Point → Label) (x : Point) : Prop where
  data : Seven127 A L
  two : (twice L).card = 2
  floor : 40 ≤ ∑ z, (L z).card
  no_cover : NoCover L
  mem : x ∈ triples L
  miss : ¬ (neighborsIn A (triples L) x).Nonempty

variable {A : SimpleGraph Point} {L : Point → Label} {x y z d f : Point}

theorem Two.cap (q : Two A L x) (j : y ∈ triples L) (ne : y ≠ x) :
    (label A univ x y).card ≤ 1 :=
  common_cap q.data q.no_cover q.mem q.miss j ne

theorem Two.apart (q : Two A L x) (i : y ∈ triples L) : ¬ A.Adj x y :=
  fun e => q.miss ⟨y,mem_neighbors.mpr ⟨i,e⟩⟩

theorem Two.hit (q : Two A L x) (m : d ∈ twice L) : A.Adj x d :=
  (q.data.second q.mem q.miss (mem_filter.mp m).2).1

private theorem Two.no_pair (q : Two A L x) : NoPair A L := by
  intro u i v j e l r
  obtain ⟨a,m,b,n,ne⟩ := one_lt_card.mp (show 1 < (twice L).card by rw [q.two] <;> decide)
  have p := q.data
  have first : (L a).card = 2 := (mem_filter.mp m).2
  have last : (L b).card = 2 := (mem_filter.mp n).2
  have overlap : ¬ Disjoint (L a) (L b) := by
    intro dis
    have bound := card_le_card (union_subset (near_triple p.rows (q.hit m))
      (near_triple p.rows (q.hit n)))
    rw [card_union_of_disjoint dis,first,last,other_three (mem_triple.mp q.mem)] at bound
    omega
  have together (y) (t : y ∈ triples L) (ny : y ≠ x) (ya : A.Adj y a) (yb : A.Adj y b) :
      False :=
    ne (card_le_one_iff.mp (q.cap t ny) (mem_label.mpr ⟨mem_univ _,q.hit m,ya⟩)
      (mem_label.mpr ⟨mem_univ _,q.hit n,yb⟩))
  rcases p.edge_hit (double_spare p.rows first) i j e l r with s|s <;>
    rcases p.edge_hit (double_spare p.rows last) i j e l r with t|t
  · exact together u i (fun eq => q.apart j (eq ▸ e)) s t
  · exact overlap (opposite_doubles p.rows i j e s t)
  · exact overlap (opposite_doubles p.rows j i e.symm s t)
  exact together v j (fun eq => q.apart i (eq ▸ e.symm)) s t

private theorem Two.another (q : Two A L x) (z : Point) (hi : 2 ≤ (L z).card)
    (ne : x ≠ z) : ∃ w ∈ neighborsIn A (triples L) z, w ≠ x := by
  by_cases two : (L z).card = 2
  · exact exists_mem_ne (q.data.second q.mem q.miss two).2 x
  have j : z ∈ triples L := mem_triple.mpr (by have := q.data.small z; omega)
  by_cases h : (neighborsIn A (triples L) z).Nonempty
  · obtain ⟨w,m⟩ := h
    exact ⟨w,m,fun eq => q.apart j (eq ▸ (mem_neighbors.mp m).2.symm)⟩
  have both : twice L ⊆ label A univ x z := by
    intro v m
    exact mem_label.mpr ⟨mem_univ _,q.hit m,(q.data.second j h (mem_filter.mp m).2).1⟩
  have := (card_le_card both).trans (q.cap j ne.symm)
  rw [q.two] at this
  omega

theorem Two.paths (q : Two A L x) :
    ∃ a b, Center A L a ∧ Center A L b ∧ b ∉ block L (L a) ∧
      (block L (L a)).card = 3 ∧ (block L (L b)).card = 3 ∧
      ∀ z ≠ x, OnSide (L z) (L a) ∨ OnSide (L z) (L b) := by
  have p := q.data
  obtain ⟨a,b,c,f,diff,cover⟩ := centers_of_miss p.rows p.size p.small q.two.ge q.no_pair
    q.floor q.another
  have k := mem_triple.mp c.mem
  have j := mem_triple.mp f.mem
  have out : x ∉ block L (L a) ∪ block L (L b) := by
    intro m
    have side : SideCover L (L a) (L b) := by
      intro z
      by_cases e : z = x
      · subst z; exact (mem_union.mp m).imp side_of_block side_of_block
      exact cover z e
    exact q.no_cover a c.mem b f.mem side
  have sub := union_subset (block_sub (L := L) k) (block_sub j)
  have le := card_le_card (insert_subset q.mem sub)
  rw [card_insert_of_notMem out,card_union_of_disjoint (block_disjoint diff),p.size] at le
  have := block_degree p.rows c.mem
  have := block_degree p.rows f.mem
  have := c.deg
  have := f.deg
  exact ⟨a,b,c,f,diff,by omega,by omega,cover⟩

end Erdos151.MarkSums.TripleBlocks.CutMissTriple
