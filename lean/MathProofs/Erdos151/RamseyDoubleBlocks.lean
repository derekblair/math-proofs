import MathProofs.Erdos151.RamseyMissingTriple

/-! Apart from the possible isolated triple every occupied block
uses at least three places. Every positive vertex except the one
missing the triples fits on one of these partitions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}


def NoPair (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ u ∈ triples L, ∀ v ∈ triples L, A.Adj u v →
    (neighborsIn A (triples L) u).card = 1 →
    (neighborsIn A (triples L) v).card = 1 → False

theorem large_block (h : Rows A L) (no : NoPair A L) (i : x ∈ triples L)
    (hit : (neighborsIn A (triples L) x).Nonempty) : 3 ≤ (block L (L x)).card := by
  obtain ⟨z,u⟩ := hit
  obtain ⟨j,e⟩ := mem_neighbors.mp u
  have left := block_degree h i
  have right := block_degree h j
  have opp := opposite_class h (mem_triple.mp i) (x := x) (mem_cls.mpr rfl) u
  rw [mem_cls.mp opp,block_other] at right
  have := card_pos.mpr (show (neighborsIn A (triples L) x).Nonempty from ⟨z,u⟩)
  have := card_pos.mpr (show (neighborsIn A (triples L) z).Nonempty from
    ⟨x,mem_neighbors.mpr ⟨i,e.symm⟩⟩)
  by_contra! few
  exact no x i z j e (by omega) (by omega)

theorem FourDoubles.blocks (p : FourDoubles A L) (no : NoPair A L)
    (big : 2 ≤ (L x).card) (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    ∃ K J : Label, K.card = 3 ∧ J.card = 3 ∧
      ∀ y ∈ triples L, y ≠ x → y ∈ block L K ∪ block L J := by
  have size := p.size
  have three (z) (i : z ∈ triples L) (ne : z ≠ x) : 3 ≤ (block L (L z)).card := by
    have := mem_triple.mp i
    obtain ⟨w,j,_⟩ := p.another big miss (y := z) (by omega) ne.symm
    exact large_block p.rows no i ⟨w,j⟩
  have outside : ¬ triples L ⊆ {x} := by
    intro sub
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨a,i,diff⟩ := not_subset.mp outside
  have left := three a i (fun eq => diff (mem_singleton.mpr eq))
  by_cases single : ∀ z ∈ triples L, z ≠ x → z ∈ block L (L a)
  · exact ⟨L a,L a,mem_triple.mp i,mem_triple.mp i,fun z j ne => mem_union_left _ (single z j ne)⟩
  push Not at single
  obtain ⟨b,j,ne,out⟩ := single
  have right := three b j ne
  refine ⟨L a,L b,mem_triple.mp i,mem_triple.mp j,?_⟩
  intro c k nc
  by_contra bad
  have dis := block_disjoint out
  have sub := union_subset (block_sub (L := L) (mem_triple.mp i)) (block_sub (mem_triple.mp j))
  have sep := disjoint_union_left.mpr
    ⟨block_disjoint (fun u => bad (mem_union_left _ u) : c ∉ block L (L a)),
     block_disjoint (fun u => bad (mem_union_right _ u) : c ∉ block L (L b))⟩
  have all := card_le_card (union_subset sub (block_sub (mem_triple.mp k)))
  rw [card_union_of_disjoint sep,card_union_of_disjoint dis] at all
  have := three c k nc
  omega

theorem FourDoubles.ceiling (p : FourDoubles A L) (no : NoPair A L)
    (big : 2 ≤ (L x).card) (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    (∑ z, (L z).card) ≤ 44 + (L x).card := by
  obtain ⟨K,J,k,j,cover⟩ := p.blocks no big miss
  have side (z) (i : z ∈ univ \ {x}) : OnSide (L z) K ∨ OnSide (L z) J := by
    by_cases one : (L z).card ≤ 1
    · exact .inl (side_small K one)
    have ne : x ≠ z := fun eq => (mem_sdiff.mp i).2 (mem_singleton.mpr eq.symm)
    obtain ⟨w,u,v⟩ := p.another big miss (y := z) (by omega) ne
    obtain ⟨t,e⟩ := mem_neighbors.mp u
    exact (mem_union.mp (cover w t v)).imp (side_opposite p.rows e) (side_opposite p.rows e)
  have := two_partitions_on p.rows side k j
  rw [← sum_sdiff (f := fun z => (L z).card) (subset_univ {x}),sum_singleton]
  omega

end Erdos151.MarkSums.TripleBlocks
