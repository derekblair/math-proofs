import MathProofs.Erdos151.RamseyHighSixSlots

/-! Neighbors outside the four-vertex block and the two possible orientations of a partition. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
theorem outside_side (k : K.card = 3) (i : x ∈ triples L \ block L K) :
    ¬ OnSide (L x) K := by
  obtain ⟨t,out⟩ := mem_sdiff.mp i
  intro side
  apply out
  rw [mem_block]
  exact side.imp (fun u => eq_of_subset_of_card_le u (by rw [k,mem_triple.mp t]))
    (fun u => eq_of_subset_of_card_le u (by rw [other_three k,mem_triple.mp t]))

theorem outside_neighbors (p : HighSix.Profile A L) (miss : ¬ OnSide (L z) K)
    (rest : triples L \ block L K = {x,y}) :
    neighborsIn A (triples L) z ⊆ {x,y} := by
  rw [← rest]
  intro w n
  obtain ⟨u,e⟩ := mem_neighbors.mp n
  exact mem_sdiff.mpr ⟨u,fun i => miss (side_opposite p.rows e i)⟩

theorem end_need (p : HighSix.Profile A L) (k : K.card = 3)
    (rest : triples L \ block L K = {x,y}) :
    3 ≤ (neighborsIn A (twice L) x).card ∧
    (¬ A.Adj x y → 5 ≤ (neighborsIn A (twice L) x).card) := by
  have i : x ∈ triples L \ block L K := by rw [rest]; simp
  have sub := outside_neighbors p (outside_side k i) rest
  have inc : neighborsIn A (triples L) x ⊆ {y} := by
    intro z m
    exact (mem_insert.mp (sub m)).resolve_left (mem_neighbors.mp m).2.ne.symm
  have a := card_le_card inc
  rw [card_singleton] at a
  have := p.demand (mem_sdiff.mp i).1
  refine ⟨by omega,fun no => ?_⟩
  have eq : neighborsIn A (triples L) x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z m
    exact no (by rw [← mem_singleton.mp (inc m)]; exact (mem_neighbors.mp m).2)
  rw [eq,card_empty] at this
  omega

theorem cell_partition (K J : Label) :
    (K ∩ J).card + (K ∩ other J).card = K.card := by
  have eq : K \ (K ∩ J) = K ∩ other J := by
    ext a
    simp only [mem_sdiff,mem_inter,mem_other]
    tauto
  rw [add_comm,← eq,card_sdiff_add_card_eq_card inter_subset_left]

theorem off_rest (p : Full A L) (k : K.card = 3)
    (rest : triples L \ block L K = {x,y}) (i : y ∈ triples L) :
    ∃ z ∈ twice L, ¬ OnSide (L z) K ∧ ¬ OnSide (L z) (L y) ∧
      2 ≤ (neighborsIn A (twice L) z).card := by
  obtain ⟨z,ne,l,r⟩ := p.escape k (mem_triple.mp i) x
  have lo : 1 < (L z).card := lt_of_not_ge (fun h => l (side_small _ h))
  have out : z ∉ triples L := by
    intro t
    have a : z ∈ triples L \ block L K := mem_sdiff.mpr ⟨t,fun w => l (side_of_block w)⟩
    rw [rest] at a
    have eq := mem_singleton.mp ((mem_insert.mp a).resolve_left ne)
    exact r (by rw [eq]; exact .inl (Subset.refl _))
  rw [mem_triple] at out
  have d : (L z).card = 2 := by have := p.small z; omega
  have sub : neighborsIn A (triples L) z ⊆ {x} := by
    intro w m
    rcases mem_insert.mp (outside_neighbors p.toProfile l rest m) with u|u
    · exact mem_singleton.mpr u
    have e : A.Adj z y := by rw [← mem_singleton.mp u]; exact (mem_neighbors.mp m).2
    exact (r (.inr (near_triple p.rows e.symm))).elim
  have n := card_le_card sub
  rw [card_singleton] at n
  have := p.need z
  exact ⟨z,mem_two.mpr d,l,r,by omega⟩

end Full

end Erdos151.MarkSums.HighSix
