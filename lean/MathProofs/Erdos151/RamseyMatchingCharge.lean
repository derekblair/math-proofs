import MathProofs.Erdos151.RamseyMatchingUnion

/-! If the two doubles cover every triple, each edge uses
both doubles. Include both in the charge for its partition. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {d f x y : Point}

private theorem charge_both (p : FiveMatching A L) {K : Label}
    (s : BothSides L K) (size : (block L K).card = 2)
    (fits : ∀ z ∈ twice L, OnSide (L z) K) : 1 ≤ links A (blank L) (block L K) := by
  have each (z : Point) (_ : z ∈ univ) :
      2*zeroWt (L z).card + (if z ∈ once L then 1 else 0) +
        (if z ∈ twice L then 1 else 0) ≤ partitionCost (L z) K := by
    by_cases empty : (L z).card = 0
    · simp [mem_once,twice,card_eq_zero.mp empty,zeroWt,partitionCost,entryCost]
    by_cases pair : z ∈ twice L
    · have two : (L z).card = 2 := (mem_filter.mp pair).2
      have := cost_one two.le (fits z pair)
      rw [if_pos pair]
      simp only [zeroWt,mem_once]
      split_ifs <;> omega
    rw [if_neg pair]
    by_cases one : (L z).card ≤ 1
    · have := cost_one (show (L z).card ≤ 2 by omega) (side_small K one)
      simp only [zeroWt,mem_once]
      split_ifs <;> omega
    simp only [zeroWt,mem_once]
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,p.budget.six,p.budget.count,p.two] at total
  have := partition_charge p.budget.toRows s
  omega

theorem FiveMatching.cover_charge (p : FiveMatching A L) (pair : twice L = {d,f})
    (hit : ∀ z ∈ triples L, A.Adj z d ∨ A.Adj z f)
    (i : x ∈ triples L) (j : y ∈ triples L) (e : A.Adj x y) :
    1 ≤ links A (blank L) (block L (L x)) := by
  have h := p.budget.toRows
  obtain ⟨sides,size⟩ := p.edge_sides i j e
  have use_both (z) (a : z ∈ twice L) : A.Adj x z ∨ A.Adj y z := by
    rw [pair,mem_insert,mem_singleton] at a
    rcases hit x i with l|l <;> rcases hit y j with r|r
    · exact (h.thin.tf (mem_univ x) (mem_univ y) (mem_univ d) e l r).elim
    · rcases a with rfl|rfl
      · exact .inl l
      exact .inr r
    · rcases a with rfl|rfl
      · exact .inr r
      exact .inl l
    exact (h.thin.tf (mem_univ x) (mem_univ y) (mem_univ f) e l r).elim
  apply charge_both p sides size
  intro z a
  rcases use_both z a with l|r
  · exact side_opposite h l.symm (self_block L x)
  have right := opposite_class h sides.three (x := x) (mem_cls.mpr rfl)
    (mem_neighbors.mpr ⟨j,e⟩)
  exact side_opposite h r.symm (mem_union_right _ right)

private theorem edge_of_mass {S : Finset Point} (pos : 0 < mass A S) :
    ∃ x ∈ S, ∃ y ∈ S, A.Adj x y := by
  by_contra! no
  have ind : Independent A S := fun {x y} i j => no x i y j
  have zero : mass A S = 0 := links_independent ind
  omega

theorem FiveMatching.impossible (p : FiveMatching A L) : False := by
  obtain ⟨d,f,ne,pair⟩ := card_eq_two.mp p.two
  have a : d ∈ twice L := by rw [pair]; simp
  have b : f ∈ twice L := by rw [pair]; simp
  let B := neighborsIn A (triples L) d
  let C := neighborsIn A (triples L) f
  have sub : B ∪ C ⊆ triples L := union_subset (filter_subset _ _) (filter_subset _ _)
  have eq : links A (triples L) (twice L) = (B ∪ C).card := by
    rw [card_union_of_disjoint (p.no_share a b ne pair),links_flip,links,pair,sum_pair ne]
  have h := p.budget.toRows
  have cap := LowPairs.mass_bound h.thin.tf (twice L)
  rw [p.two] at cap
  have := card_le_card sub
  have := p.five
  have := p.need
  have := p.limit
  have full := eq_of_subset_of_card_le sub (by omega)
  have hit (z) (i : z ∈ triples L) : A.Adj z d ∨ A.Adj z f := by
    rw [← full] at i
    exact (mem_union.mp i).imp (fun u => (mem_neighbors.mp u).2.symm)
      (fun u => (mem_neighbors.mp u).2.symm)
  obtain ⟨x,i,y,j,e⟩ := edge_of_mass (show 0 < mass A (triples L) by omega)
  have first := p.cover_charge pair hit i j e
  obtain ⟨sides,size⟩ := p.edge_sides i j e
  have inc := block_sub (L := L) sides.three
  have bound := LowPairs.mass_bound h.thin.tf (block L (L x))
  rw [size] at bound
  have := block_split h sides.three _ (Subset.refl _) inc
  obtain ⟨u,m,v,n,g⟩ := edge_of_mass (show 0 < mass A (triples L \ block L (L x)) by omega)
  have second := p.cover_charge pair hit (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 g
  have dis := block_disjoint (mem_sdiff.mp m).2
  have le := links_mono (G := A) (U := blank L)
    (union_subset inc (block_sub (L := L) (mem_triple.mp (mem_sdiff.mp m).1)))
  rw [links_flip A (_ ∪ _),links_flip A (triples L),links_split dis] at le
  omega

end Erdos151.MarkSums.TripleBlocks
