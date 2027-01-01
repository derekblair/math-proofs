import MathProofs.Erdos151.RamseyFiveMatching

/-! A common neighbor of the two doubles among the five triples
has a determined label. Its multiplicity is at most two. Two copies
cannot have an opposite neighbor in the matching. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}
  {d f x y : Point}

theorem private_copies (h : Rows A L) (many : 21 ≤ (once L).card)
    (k : K.card = 3) : (cls L K).card ≤ 2 := by
  by_contra! high
  let S := K.biUnion (group L)
  have th : Thin A S 3 := by
    apply adjoin_class (n := 3) h k (by omega)
    intro z i
    obtain ⟨a,m,u⟩ := mem_biUnion.mp i
    have one : (L z).card = 1 := by rw [(mem_filter.mp u).2,card_singleton]
    have sub : L z ⊆ K := by rw [(mem_filter.mp u).2]; exact singleton_subset_iff.mpr m
    exact (mem_filter.mp (kept_nonblank (x := z) h (by omega) (by omega) sub)).2
  have dis : (K : Set (Fin 6)).PairwiseDisjoint (group L) :=
    fun _ _ _ _ ne => groups_disjoint ne
  have size : S.card = privateSum L K := card_biUnion dis
  have cap := private_bound h (other K)
  rw [other_three k] at cap
  have := private_split L K
  have := th.excludes (ramsey_four _)
  omega

theorem FiveMatching.edge_sides (p : FiveMatching A L)
    (i : x ∈ triples L) (j : y ∈ triples L) (e : A.Adj x y) :
    BothSides L (L x) ∧ (block L (L x)).card = 2 := by
  have h := p.budget.toRows
  have k := mem_triple.mp i
  have l := other_three k
  have left : x ∈ cls L (L x) := mem_cls.mpr rfl
  have right := opposite_class h k left (mem_neighbors.mpr ⟨j,e⟩)
  have many : 16 ≤ (once L).card := by rw [p.budget.count]; omega
  have sides : BothSides L (L x) :=
    ⟨k,⟨card_pos.mpr ⟨x,left⟩,class_four h k many⟩,
      ⟨card_pos.mpr ⟨y,right⟩,class_four h l many⟩⟩
  have cost := one_charge h sides
  rw [p.budget.six,p.budget.count] at cost
  have := p.light
  have := sides.left
  have := sides.right
  have := block_size L (L x)
  exact ⟨sides,by omega⟩

theorem FiveMatching.shared_label (p : FiveMatching A L)
    (a : d ∈ twice L) (b : f ∈ twice L) (ne : d ≠ f)
    (i : x ∈ neighborsIn A (triples L) d ∩ neighborsIn A (triples L) f) :
    L d ∪ L f = other (L x) := by
  obtain ⟨u,v⟩ := mem_inter.mp i
  obtain ⟨j,r⟩ := mem_neighbors.mp u
  have h := p.budget.toRows
  have sub := union_subset (near_triple h r.symm) (near_triple h (mem_neighbors.mp v).2.symm)
  apply eq_of_subset_of_card_le sub
  rw [other_three (mem_triple.mp j)]
  by_contra! small
  have first : (L d).card = 2 := (mem_filter.mp a).2
  have second : (L f).card = 2 := (mem_filter.mp b).2
  have l : L d = L d ∪ L f := eq_of_subset_of_card_le subset_union_left (by omega)
  have r' : L f = L d ∪ L f := eq_of_subset_of_card_le subset_union_right (by omega)
  exact p.distinct d a f b ne (l.trans r'.symm)

theorem FiveMatching.shared_limit (p : FiveMatching A L)
    (a : d ∈ twice L) (b : f ∈ twice L) (ne : d ≠ f)
    (two : 2 ≤ (neighborsIn A (triples L) d ∩ neighborsIn A (triples L) f).card) :
    let B := neighborsIn A (triples L) d ∩ neighborsIn A (triples L) f
    B.card ≤ 2 ∧ ∀ z ∈ B, (neighborsIn A (triples L) z).card = 0 := by
  let B := neighborsIn A (triples L) d ∩ neighborsIn A (triples L) f
  have sub (z) (u : z ∈ B) : B ⊆ cls L (L z) := by
    intro w v
    have eq := (p.shared_label a b ne v).symm.trans (p.shared_label a b ne u)
    exact mem_cls.mpr (by simpa only [other_other] using congrArg other eq)
  have inside : B ⊆ triples L := fun _ i => (mem_neighbors.mp (mem_inter.mp i).1).1
  change 2 ≤ B.card at two
  obtain ⟨z,u⟩ := card_pos.mp (show 0 < B.card by omega)
  have cap := private_copies p.budget.toRows p.budget.count.ge (mem_triple.mp (inside u))
  refine ⟨(card_le_card (sub z u)).trans cap,?_⟩
  intro w v
  by_contra! pos
  obtain ⟨y,r⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
  obtain ⟨j,e⟩ := mem_neighbors.mp r
  obtain ⟨sides,size⟩ := p.edge_sides (inside v) j e
  have := sides.right
  have := card_le_card (sub w v)
  rw [block_size] at size
  omega

end Erdos151.MarkSums.TripleBlocks
