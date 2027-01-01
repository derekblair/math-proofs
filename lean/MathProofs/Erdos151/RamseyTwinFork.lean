import MathProofs.Erdos151.RamseyTwinSupport

/-! With two doubles at 128 edges the two leaves have exactly
the same positive neighbors. The first deletion leaves 83 edges
and the second forces nine edges between the exclusive sets. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

def TwinFork (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∃ x, Fork A L x ∧
    ∀ u ∈ neighborsIn A (triples L) x, ∀ v ∈ neighborsIn A (triples L) x, u ≠ v →
      TwinCut A u v ∧ Thin A (exclusiveNeighbors A u v ∪ exclusiveNeighbors A v u) 4

private theorem shared_double (p : Fork A L x) (m : mass A univ = 256)
    (two : (twice L).card = 2) :
    ∃ d ∈ twice L, ∀ y ∈ neighborsIn A (triples L) x,
      A.Adj y d ∧ ∀ z ∈ twice L, A.Adj y z → z = d := by
  have h := p.split.rows
  have pair (z) (i : z ∈ twice L) : (L z).card = 2 := (mem_filter.mp i).2
  obtain ⟨b,i,c,j,ne⟩ := one_lt_card.mp (show 1 < (twice L).card by omega)
  have hit (y) (k : y ∈ neighborsIn A (triples L) x) :
      ∃ z ∈ twice L, A.Adj y z := by
    rcases spare_doubles h m.ge p.split.size ne (pair b i) (pair c j)
        (mem_neighbors.mp k).1 (p.leaf k) with e|e
    · exact ⟨b,i,e⟩
    exact ⟨c,j,e⟩
  have inc (y) (k : y ∈ neighborsIn A (triples L) x) (z) (e : A.Adj y z) : L z ⊆ L x := by
    have sub := near_triple h e
    rw [p.sides.2.2] at k
    rwa [mem_cls.mp k,other_other] at sub
  obtain ⟨a,t⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) x).card by
    rw [p.degree]; omega)
  obtain ⟨d,w,e⟩ := hit a t
  refine ⟨d,w,?_⟩
  intro y k
  have unique (z) (n : z ∈ twice L) (f : A.Adj y z) : z = d := by
    by_contra diff
    have sep := p.separate m.ge diff (pair z n) (pair d w)
    have bound := card_le_card (union_subset (inc y k z f) (inc a t d e))
    rw [card_union_of_disjoint sep,pair z n,pair d w,mem_triple.mp p.center] at bound
    omega
  obtain ⟨z,n,f⟩ := hit y k
  exact ⟨(unique z n f) ▸ f,unique⟩

theorem Fork.twin_fork (p : Fork A L x) (m : mass A univ = 256)
    (two : (twice L).card = 2) : TwinFork A L := by
  obtain ⟨d,w,hit⟩ := shared_double p m two
  have h := p.split.rows
  have tight : mass A univ + (twice L).card = 258 := by omega
  have six (z) (j : z ∈ triples L) := seven_six h p.split.size tight j
  have nd : d ∉ triples L := by
    intro j
    have first := mem_triple.mp j
    have last : (L d).card = 2 := (mem_filter.mp w).2
    omega
  have diff : x ≠ d := fun eq => nd (eq ▸ p.center)
  have deg := seven_degree h p.split.size tight d
  rw [if_neg nd,if_pos w] at deg
  have close (y) (i : y ∈ neighborsIn A (triples L) x) (z) (k : z ∈ ({x,d} : Finset Point)) :
      A.Adj y z := by
    rcases mem_insert.mp k with e|j
    · rw [e]
      exact (mem_neighbors.mp i).2.symm
    rw [mem_singleton.mp j]
    exact (hit y i).1
  refine ⟨x,p,?_⟩
  intro u i v j ne
  have shared : ({x,d} : Finset Point) ⊆ label A univ u v :=
    fun z k => mem_label.mpr ⟨mem_univ _,close u i z k,close v j z k⟩
  have cut : TwinCut A u v := by
    refine twin_pair h.thin ne (six u (mem_neighbors.mp i).1) (six v (mem_neighbors.mp j).1)
      (card_pair_eq_two_iff.mpr diff) shared ?_ ?_
    · rw [links,sum_pair diff,six x p.center]
      omega
    intro z out adj
    obtain ⟨y,k,e⟩ : ∃ y ∈ neighborsIn A (triples L) x, A.Adj y z := adj.elim
      (fun e => ⟨u,i,e⟩) (fun e => ⟨v,j,e⟩)
    have nt : z ∉ triples L := by
      intro t
      have a : z ∈ neighborsIn A (triples L) y := mem_neighbors.mpr ⟨t,e⟩
      have b : x ∈ neighborsIn A (triples L) y :=
        mem_neighbors.mpr ⟨p.center,(mem_neighbors.mp k).2.symm⟩
      exact out (mem_insert.mpr (.inl (card_le_one_iff.mp (p.leaf k).le a b)))
    have no : z ∉ twice L := fun t => out (mem_insert.mpr
      (.inr (mem_singleton.mpr ((hit y k).2 z t e))))
    have eq := seven_degree h p.split.size tight z
    rw [if_neg nt,if_neg no] at eq
    omega
  have same : L u = L v := by
    rw [p.sides.2.2] at i j
    exact (mem_cls.mp i).trans (mem_cls.mp j).symm
  exact ⟨cut,cut.cap h (mem_neighbors.mp i).1 same⟩

end Erdos151.MarkSums.TripleBlocks
