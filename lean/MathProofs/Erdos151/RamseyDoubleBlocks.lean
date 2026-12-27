import MathProofs.Erdos151.RamseyMissingTriple

/-! Apart from the possible isolated triple every occupied block
uses at least three places. Every positive vertex except the one
missing the triples fits on one of these partitions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

def NoPair (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ u ∈ triples L, ∀ v ∈ triples L, A.Adj u v →
    (neighborsIn A (triples L) u).card = 1 →
    (neighborsIn A (triples L) v).card = 1 → False

structure Center (A : SimpleGraph Point) (L : Point → Label) (x : Point) : Prop where
  mem : x ∈ triples L
  deg : 2 ≤ (neighborsIn A (triples L) x).card

theorem near_center (h : Rows A L) (no : NoPair A L) (i : x ∈ triples L)
    (hit : (neighborsIn A (triples L) x).Nonempty) :
    ∃ a, Center A L a ∧ x ∈ block L (L a) := by
  by_cases big : 2 ≤ (neighborsIn A (triples L) x).card
  · exact ⟨x,⟨i,big⟩,self_block _ _⟩
  have := card_pos.mpr hit
  obtain ⟨z,u⟩ := hit
  obtain ⟨j,e⟩ := mem_neighbors.mp u
  have v : x ∈ neighborsIn A (triples L) z := mem_neighbors.mpr ⟨i,e.symm⟩
  have := card_pos.mpr (show (neighborsIn A (triples L) z).Nonempty from ⟨x,v⟩)
  have one : (neighborsIn A (triples L) z).card ≠ 1 := no x i z j e (by omega)
  exact ⟨z,⟨j,by omega⟩,mem_union_right _
    (opposite_class h (mem_triple.mp j) (x := z) (mem_cls.mpr rfl) v)⟩

theorem centers_of_miss (h : Rows A L) (size : (triples L).card = 7)
    (small : ∀ z, (L z).card ≤ 3) (many : 3 ≤ (twice L).card) (no : NoPair A L)
    (floor : 40 ≤ ∑ z, (L z).card)
    (another : ∀ z, 2 ≤ (L z).card → x ≠ z → ∃ w ∈ neighborsIn A (triples L) z, w ≠ x) :
    ∃ a b, Center A L a ∧ Center A L b ∧ b ∉ block L (L a) ∧
      ∀ z ≠ x, OnSide (L z) (L a) ∨ OnSide (L z) (L b) := by
  have near (z) (hi : 2 ≤ (L z).card) (ne : z ≠ x) :
      ∃ a, Center A L a ∧ OnSide (L z) (L a) := by
    obtain ⟨w,u,v⟩ := another z hi ne.symm
    obtain ⟨t,e⟩ := mem_neighbors.mp u
    have hit : (neighborsIn A (triples L) w).Nonempty := by
      by_contra bad
      obtain ⟨_,j,_⟩ := another w (by have := mem_triple.mp t; omega) v.symm
      exact bad ⟨_,j⟩
    obtain ⟨a,c,m⟩ := near_center h no t hit
    exact ⟨a,c,side_opposite h e m⟩
  have outside : ¬ twice L ⊆ {x} := by
    intro sub
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨d,j,diff⟩ := not_subset.mp outside
  have two : (L d).card = 2 := (mem_filter.mp j).2
  obtain ⟨a,c,_⟩ := near d two.ge (fun e => diff (mem_singleton.mpr e))
  have outside : ∃ z, z ≠ x ∧ ¬ OnSide (L z) (L a) := by
    by_contra! all
    have := one_partition h (mem_triple.mp c.mem) {x}
      (fun z u => all z (fun e => u (mem_singleton.mpr e)))
    rw [sum_singleton] at this
    have := small x
    omega
  obtain ⟨z,ne,out⟩ := outside
  obtain ⟨b,f,s⟩ := near z (by by_contra! one; exact out (side_small _ (by omega))) ne
  have diff : b ∉ block L (L a) := by
    intro u
    rcases mem_block.mp u with eq|eq
    · rw [eq] at s; exact out s
    rw [eq] at s
    exact out (by simpa only [other_other] using s.flip)
  refine ⟨a,b,c,f,diff,?_⟩
  intro w nw
  by_cases one : (L w).card ≤ 1
  · exact .inl (side_small _ one)
  obtain ⟨u,g,v⟩ := near w (by omega) nw
  have lift (r) (m : u ∈ block L (L r)) : OnSide (L w) (L r) := by
    rcases mem_block.mp m with eq|eq
    · rwa [eq] at v
    rw [eq] at v
    simpa only [other_other] using v.flip
  by_cases left : u ∈ block L (L a)
  · exact .inl (lift a left)
  by_cases right : u ∈ block L (L b)
  · exact .inr (lift b right)
  have three (r) (t : Center A L r) : 3 ≤ (block L (L r)).card := by
    have := block_degree h t.mem
    have := t.deg
    omega
  have sub := union_subset (block_sub (L := L) (mem_triple.mp c.mem))
    (block_sub (mem_triple.mp f.mem))
  have sep := disjoint_union_left.mpr ⟨block_disjoint left,block_disjoint right⟩
  have all := card_le_card (union_subset sub (block_sub (mem_triple.mp g.mem)))
  rw [card_union_of_disjoint sep,card_union_of_disjoint (block_disjoint diff),size] at all
  have := three a c
  have := three b f
  have := three u g
  omega

theorem FourDoubles.center_cover (p : FourDoubles A L) (no : NoPair A L)
    (floor : 40 ≤ ∑ z, (L z).card) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    ∃ a b, Center A L a ∧ Center A L b ∧ b ∉ block L (L a) ∧
      ∀ z ≠ x, OnSide (L z) (L a) ∨ OnSide (L z) (L b) := by
  exact centers_of_miss p.rows p.size p.small (by rw [p.four]; omega) no floor
    (fun _ hi ne => p.another big miss hi ne)

theorem FourDoubles.ceiling (p : FourDoubles A L) (no : NoPair A L)
    (big : 2 ≤ (L x).card) (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    (∑ z, (L z).card) ≤ 44 + (L x).card := by
  by_cases floor : 40 ≤ ∑ z, (L z).card
  · obtain ⟨a,b,c,f,_,cover⟩ := p.center_cover no floor big miss
    have bound := two_partitions_on (S := univ \ {x}) p.rows
      (fun z i => cover z (fun e => (mem_sdiff.mp i).2 (mem_singleton.mpr e)))
      (mem_triple.mp c.mem) (mem_triple.mp f.mem)
    rw [← sum_sdiff (f := fun z => (L z).card) (subset_univ {x}),sum_singleton]
    omega
  omega

end Erdos151.MarkSums.TripleBlocks
