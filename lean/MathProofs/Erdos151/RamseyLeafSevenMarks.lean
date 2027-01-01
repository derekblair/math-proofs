import MathProofs.Erdos151.RamseyLeafSevens

/-! The middle triple and six sevens are independent.
All seven labels are contained in the middle label. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

variable {b c : Point}

theorem common_side (p : Five A L) (t : Chain A L x b c y z) :
    (insert b (hitsR A x ∪ hitsR A c)).biUnion L ⊆ L b := by
  have same {v w} (j : v ∈ triples L) (e : A.Adj v b) (f : A.Adj v w) : L w ⊆ L b := by
    have eq : L b = other (L v) := eq_of_subset_of_card_le (near_triple p.rows e)
      (by rw [other_three (mem_triple.mp j),mem_triple.mp t.tb] <;> omega)
    rw [eq]
    exact near_triple p.rows f
  intro a i
  obtain ⟨w,m,h⟩ := mem_biUnion.mp i
  rcases mem_insert.mp m with rfl|j
  · exact h
  rcases mem_union.mp j with l|r
  · exact same t.tx t.xb (mem_neighbors.mp l).2 h
  exact same t.tc t.bc.symm (mem_neighbors.mp r).2 h

theorem seven_free (p : Five A L) (t : Chain A L x b c y z) :
    Independent A (insert b (hitsR A x ∪ hitsR A c)) := by
  have ind : Independent A (hitsR A x) :=
    (neighbors_independent p.rows.thin.tf (mem_univ x)).subset
      (filter_subset_filter _ (subset_univ _))
  have no {v w} (i : v ∈ hitsR A c) (j : w ∈ sevens A) (e : A.Adj v w) : False := by
    have m : w ∈ hitsR A v := mem_neighbors.mpr ⟨j,e⟩
    rw [card_eq_zero.mp (p.quiet t i)] at m
    exact notMem_empty _ m
  have both : Independent A (hitsR A x ∪ hitsR A c) := by
    intro u v l r e
    rcases mem_union.mp l with a|a <;> rcases mem_union.mp r with d|d
    · exact ind a d e
    · exact no d (mem_neighbors.mp a).1 e.symm
    · exact no a (mem_neighbors.mp d).1 e
    exact no a (mem_neighbors.mp d).1 e
  apply both.insert_with
  intro v i e
  rcases mem_union.mp i with l|r
  · exact p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ v) t.xb (mem_neighbors.mp l).2 e
  exact p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ v) t.bc e (mem_neighbors.mp r).2

theorem impossible (p : Five A L) : False := by
  obtain ⟨x,b,c,y,z,t⟩ := p.chain
  obtain ⟨dx,_,dc,_,_⟩ := p.chain_degrees t
  have q := (p.need_six t).1
  have rx : 2*ns A x + (hitsR A x).card = 6 := q.at_six (p.sub t.tx)
  have rc : 2*ns A c + (hitsR A c).card = 6 := q.at_six (p.sub t.tc)
  have out : b ∉ hitsR A x ∪ hitsR A c := by
    intro i
    have j : b ∈ sevens A := (mem_union.mp i).elim
      (fun l => (mem_neighbors.mp l).1) (fun r => (mem_neighbors.mp r).1)
    have := mem_sevens.mp j
    have := mem_sixes.mp (p.sub t.tb)
    omega
  have lim := p.rows.marks _ (p.seven_free t)
  rw [card_insert_of_notMem out,card_union_of_disjoint (p.chain_sevens_disjoint t)] at lim
  have := (card_le_card (p.common_side t)).trans (mem_triple.mp t.tb).le
  omega

end Erdos151.MarkSums.WalkDeficit.Five
