import MathProofs.Erdos151.RamseyHighSixLimits

/-! Double neighborhoods of triples. An isolated vertex and an isolated
edge cannot coexist. Two distinct leaves require four different doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

namespace Profile

theorem pool_union (p : HighSix.Profile A L) (i : x ∈ triples L)
    (j : y ∈ triples L) (ne : x ≠ y) :
    8 ≤ 2*(neighborsIn A (triples L) x).card + 2*(neighborsIn A (triples L) y).card +
      (neighborsIn A (twice L) x ∪ neighborsIn A (twice L) y).card := by
  have := Full.joint p i j ne
  have := card_union_add_card_inter (neighborsIn A (twice L) x) (neighborsIn A (twice L) y)
  have := p.demand i
  have := p.demand j
  omega

private theorem isolate_meets (p : HighSix.Profile A L)
    (i : x ∈ triples L) (j : y ∈ triples L) (k : z ∈ triples L)
    (e : A.Adj y z) (zero : (neighborsIn A (triples L) x).card = 0)
    (l : (neighborsIn A (triples L) y).card = 1)
    (r : (neighborsIn A (triples L) z).card = 1) :
    ∃ d ∈ twice L, A.Adj x d ∧ A.Adj y d := by
  by_contra no
  have sub : neighborsIn A (twice L) x ∪ neighborsIn A (twice L) z ⊆
      twice L \ neighborsIn A (twice L) y := by
    intro d m
    rcases mem_union.mp m with u|u
    · obtain ⟨a,b⟩ := mem_neighbors.mp u
      exact mem_sdiff.mpr ⟨a,fun v => no ⟨d,a,b,(mem_neighbors.mp v).2⟩⟩
    obtain ⟨a,b⟩ := mem_neighbors.mp u
    exact mem_sdiff.mpr ⟨a,fun v => p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ d)
      e (mem_neighbors.mp v).2 b⟩
  have bound := card_le_card sub
  rw [card_sdiff_of_subset (filter_subset _ _),p.eight] at bound
  have := p.pool_union i k (by rintro rfl; omega)
  have := p.demand j
  omega

theorem no_edge_isolate (p : HighSix.Profile A L)
    (i : x ∈ triples L) (j : y ∈ triples L) (k : z ∈ triples L)
    (e : A.Adj y z) (zero : (neighborsIn A (triples L) x).card = 0)
    (l : (neighborsIn A (triples L) y).card = 1)
    (r : (neighborsIn A (triples L) z).card = 1) : False := by
  obtain ⟨d,u,a,b⟩ := isolate_meets p i j k e zero l r
  obtain ⟨f,v,c,w⟩ := isolate_meets p i k j e.symm zero r l
  have sep := opposite_doubles p.rows j k e b w
  have bound := card_le_card (union_subset (near_triple p.rows a) (near_triple p.rows c))
  rw [card_union_of_disjoint sep,mem_two.mp u,mem_two.mp v,other_three (mem_triple.mp i)] at bound
  omega

end Profile
end Erdos151.MarkSums.HighSix
