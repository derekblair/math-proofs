import MathProofs.Erdos151.RamseyFive129Distance

/-! Two degree-five triples would spend all four spare units in
their disjoint neighborhoods. The other three triples would have
to form a perfect matching. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five129
open Frozen SixPairs TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

def fives (A : SimpleGraph Point) (L : Point → Label) :=
  (triples L).filter fun z => (neighborsIn A univ z).card = 5

private theorem remote_eq (h : Rows A L) (m : mass A univ = 258)
    (size : (triples L).card = 5) (tx : x ∈ triples L) (ty : y ∈ triples L)
    (dx : (neighborsIn A univ x).card = 5) (e : A.Adj x y)
    (zero : ∀ v, v ∉ neighborsIn A univ x ∪ neighborsIn A univ y → spare A L v = 0) :
    distant A univ x = triples L \ {x,y} := by
  let N := neighborsIn A univ x ∪ neighborsIn A univ y
  have far (z) (u : z ∈ distant A univ x) : z ∉ N := by
    intro a
    rcases mem_union.mp a with b|b
    · exact (mem_dual.mp (mem_filter.mp u).1).2.2 (mem_neighbors.mp b).2
    exact distant_apart u y e (mem_neighbors.mp b).2.symm
  have sub : distant A univ x ⊆ triples L \ {x,y} := by
    intro z u
    obtain ⟨_,zx,no⟩ := mem_dual.mp (mem_filter.mp u).1
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · by_contra out
      have pay := zero z (far z u)
      rw [spare,if_neg out] at pay
      have := distant_degree h.thin u
      omega
    simp only [mem_insert,mem_singleton]
    exact fun a => a.elim zx (by rintro rfl; exact no e)
  refine eq_of_subset_of_card_le sub ?_
  · rw [card_sdiff_of_subset (insert_subset tx (singleton_subset_iff.mpr ty)),
      size,card_pair_eq_two_iff.mpr e.ne]
    exact (requirements h.thin m dx).2.1

theorem one_five (h : Rows A L) (m : mass A univ = 258)
    (size : (triples L).card = 5)
    (deg : ∀ z ∈ triples L, (neighborsIn A (triples L) z).card ≤ 1) :
    (fives A L).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x y i j
  by_contra ne
  obtain ⟨tx,dx⟩ := mem_filter.mp i
  obtain ⟨ty,dy⟩ := mem_filter.mp j
  let N := neighborsIn A univ x ∪ neighborsIn A univ y
  have dis : Disjoint (neighborsIn A univ x) (neighborsIn A univ y) := by
    apply disjoint_left.mpr
    intro v a b
    have pos : 0 < (label A univ x y).card := card_pos.mpr
      ⟨v,mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp a).2,(mem_neighbors.mp b).2⟩⟩
    have := LowPairs.common h.thin ne dx.le dy.le (by decide)
    omega
  have used : 4 ≤ ∑ v ∈ N, spare A L v := by
    unfold N
    rw [sum_union dis]
    have := spare_need h m dx (deg x tx)
    have := spare_need h m dy (deg y ty)
    omega
  have zero (v) (out : v ∉ N) : spare A L v = 0 := by
    have bound := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert v N))
    rw [sum_insert out] at bound
    have := spare_total h
    omega
  have e : A.Adj x y := by
    by_contra no
    have out : y ∉ N := fun a => (mem_union.mp a).elim
      (fun b => no (mem_neighbors.mp b).2) (fun b => (mem_neighbors.mp b).2.ne rfl)
    have := zero y out
    simp [spare,ty,dy] at this
  have allFar := remote_eq h m size tx ty dx e zero
  have allFarY := remote_eq h m size ty tx dy e.symm (by
    intro v out
    exact zero v (by unfold N; rwa [union_comm]))
  rw [pair_comm y x] at allFarY
  have full (z) (u : z ∈ triples L) : (neighborsIn A (triples L) z).card = 1 := by
    refine le_antisymm (deg z u) ?_
    by_cases inside : z ∈ ({x,y} : Finset Point)
    · rcases mem_insert.mp inside with rfl|a
      · exact card_pos.mpr ⟨y,mem_neighbors.mpr ⟨ty,e⟩⟩
      rw [mem_singleton.mp a]
      exact card_pos.mpr ⟨x,mem_neighbors.mpr ⟨tx,e.symm⟩⟩
    have remote := allFar.symm.subset (mem_sdiff.mpr ⟨u,inside⟩)
    have unpaid : (∑ v ∈ neighborsIn A univ z, spare A L v) = 0 := by
      apply sum_eq_zero
      intro v a
      apply zero
      intro b
      have edge := (mem_neighbors.mp a).2
      rcases mem_union.mp b with c|c
      · exact distant_apart remote v (mem_neighbors.mp c).2 edge
      exact distant_apart (allFarY.symm.subset (mem_sdiff.mpr ⟨u,inside⟩))
        v (mem_neighbors.mp c).2 edge
    have line := spare_line h z
    rw [mem_triple.mp u,unpaid] at line
    omega
  obtain ⟨_,even⟩ := mass_even A (triples L)
  rw [mass,sum_congr rfl full,sum_const,smul_eq_mul,size] at even
  omega

end Erdos151.MarkSums.Five129
