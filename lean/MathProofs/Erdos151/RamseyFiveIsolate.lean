import MathProofs.Erdos151.RamseyFiveDeficit
import MathProofs.Erdos151.RamseyEdgeDoubles

/-! In a matching on five triples there is an isolated triple.
If two triples had degree five in the residual, both doubles would
meet the isolated triple. Their labels could not then serve opposite
ends of a matching edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem isolated_of_five (size : (triples L).card = 5)
    (deg : ∀ x ∈ triples L, (neighborsIn A (triples L) x).card ≤ 1) :
    ∃ x ∈ triples L, (neighborsIn A (triples L) x).card = 0 := by
  by_contra! no
  have one (x) (i : x ∈ triples L) : (neighborsIn A (triples L) x).card = 1 := by
    have := no x i
    have := deg x i
    omega
  obtain ⟨_,even⟩ := mass_even A (triples L)
  rw [mass,sum_congr rfl one,sum_const,smul_eq_mul,size] at even
  omega

theorem five_isolate (h : Rows A L) (dense : 258 ≤ mass A univ)
    (size : (triples L).card = 5) (two : (twice L).card = 2)
    (deg : ∀ x ∈ triples L, (neighborsIn A (triples L) x).card ≤ 1) :
    4 ≤ ∑ x ∈ triples L, extraCost A L x := by
  by_contra! few
  let F := (triples L).filter fun x => (neighborsIn A univ x).card = 5
  have sub : F ⊆ triples L := filter_subset _ _
  have five (x) (i : x ∈ F) : (neighborsIn A univ x).card = 5 := (mem_filter.mp i).2
  have many : 2 ≤ F.card := by
    have each (x) (i : x ∈ triples L) :
        extraCost A L x + (if (neighborsIn A univ x).card = 5 then 1 else 0) = 1 := by
      have := min_five h.thin x
      have := h.degree x
      have := mem_triple.mp i
      unfold extraCost surcharge
      split_ifs <;> omega
    have total := sum_congr (s₁ := triples L) rfl each
    rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,size] at total
    unfold F
    omega
  have need := five_deficit h dense size two sub many five
  have le (x) : (neighborsIn A F x).card ≤ (neighborsIn A (triples L) x).card :=
    card_le_card (filter_subset_filter _ sub)
  have all (x) (k : 2 ≤ (neighborsIn A (twice L) x).card) (d) (j : d ∈ twice L) :
      A.Adj x d := by
    have eq : neighborsIn A (twice L) x = twice L :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact (mem_neighbors.mp (show d ∈ neighborsIn A (twice L) x by rwa [eq])).2
  obtain ⟨z,u,zero⟩ := isolated_of_five size deg
  have hit : ∀ d ∈ twice L, A.Adj z d := by
    have row := need z u
    have := le z
    refine all z ?_
    split at row <;> omega
  have touches (x) (i : x ∈ F) : (neighborsIn A (twice L) x).Nonempty := by
    have row := need x (sub i)
    rw [if_pos i] at row
    have := deg x (sub i)
    have := le x
    exact card_pos.mp (by omega)
  have full (x) (i : x ∈ F) : ∀ d ∈ twice L, A.Adj x d := by
    refine all x ?_
    have row := need x (sub i)
    rw [if_pos i] at row
    have := deg x (sub i)
    by_contra! low
    obtain ⟨y,m⟩ := card_pos.mp (show 0 < (neighborsIn A F x).card by omega)
    obtain ⟨j,e⟩ := mem_neighbors.mp m
    obtain ⟨d,v⟩ := touches x i
    obtain ⟨f,w⟩ := touches y j
    obtain ⟨a,r⟩ := mem_neighbors.mp v
    obtain ⟨b,s⟩ := mem_neighbors.mp w
    have dis := opposite_doubles h (sub i) (sub j) e r s
    have bound := card_le_card (union_subset (near_triple h (hit d a)) (near_triple h (hit f b)))
    rw [card_union_of_disjoint dis,show (L d).card = 2 from (mem_filter.mp a).2,
      show (L f).card = 2 from (mem_filter.mp b).2,other_three (mem_triple.mp u)] at bound
    omega
  obtain ⟨x,i,y,j,ne⟩ := one_lt_card.mp (show 1 < F.card by omega)
  have shared : twice L ⊆ label A univ x y := fun d m =>
    mem_label.mpr ⟨mem_univ _,full x i d m,full y j d m⟩
  have := card_le_card shared
  have := LowPairs.common h.thin ne (five x i).le (five y j).le (by omega)
  omega

end Erdos151.MarkSums.TripleBlocks
