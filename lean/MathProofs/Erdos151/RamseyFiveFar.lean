import MathProofs.Erdos151.RamseyFiveCenter

/-! At 128 edges a five needs at least five units of deficit from
its neighbors. If this spends all the remaining spare, every distant
vertex is a center. But there are at least three distant vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five128
open Frozen TripleBlocks SixPairs

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem unused (h : Rows A L) (m : mass A univ = 256)
    (t : (blank L).card = 5) (p : (once L).card = 23)
    (five : (neighborsIn A univ x).card = 5) :
    spare A L x + 5 < (∑ z, spare A L z) + 2*(neighborsIn A (triples L) x).card := by
  by_contra! tight
  obtain ⟨need,upper⟩ := distant_five h.thin five
  have far : 3 ≤ (distant A univ x).card := by
    have limit := h.thin.private_total (mem_univ x)
    rw [five] at limit
    omega
  let N := neighborsIn A univ x
  have line (z) (_ : z ∈ N) :
      8 ≤ (neighborsIn A univ z).card + 2*(if z ∈ triples L then 1 else 0) + spare A L z := by
    unfold spare
    omega
  have total := sum_le_sum line
  unfold N at total
  rw [sum_const,smul_eq_mul,five,sum_add_distrib,sum_add_distrib,← mul_sum,neighbor_sum] at total
  unfold rowsum at upper
  have zero (z) (ne : z ≠ x) (no : ¬ A.Adj x z) : spare A L z = 0 := by
    have out : x ∉ N := fun a => (mem_neighbors.mp a).2.ne rfl
    have out' : z ∉ insert x N := fun a => no (mem_neighbors.mp ((mem_insert.mp a).resolve_left ne)).2
    have cap := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert z (insert x N)))
    rw [sum_insert out',sum_insert out] at cap
    unfold N at cap
    omega
  have center (y) (i : y ∈ distant A univ x) : Center A L y := by
    obtain ⟨_,ne,no⟩ := mem_dual.mp (mem_filter.mp i).1
    have tri : y ∈ triples L := by
      have pay := zero y ne no
      have := distant_degree h.thin i
      by_contra outside
      rw [spare,if_neg outside] at pay
      omega
    have empty : (∑ z ∈ neighborsIn A univ y, spare A L z) = 0 := by
      apply sum_eq_zero
      intro z j
      have e := (mem_neighbors.mp j).2
      exact zero z (by rintro rfl; exact no e.symm) (fun a => distant_apart i z a e)
    have charge := spare_line h y
    rw [empty,mem_triple.mp tri] at charge
    exact ⟨tri,by omega⟩
  have one : (distant A univ x).card ≤ 1 := card_le_one_iff.mpr fun {_ _} i j =>
    unique_center h t p (center _ i) (center _ j)
  omega

theorem six_triples (h : Rows A L) (m : mass A univ = 256)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ x, (L x).card) = 41) :
    (triples L).card = 6 ∧
      ∀ z ∈ Five127.markedFives A L, Center A L z := by
  have charge := quad_charge h (by omega)
  rw [m] at charge
  have count := SixBlanks.count_large h
  have budget := spare_total h
  have small (z) : (L z).card ≤ 3 := by
    by_contra! big
    have := h.degree z
    have := min_five h.thin z
    have four : (L z).card = 4 := by omega
    have i : z ∈ quads L := mem_filter.mpr ⟨mem_univ _,four⟩
    have five := quad_degree h i
    have hold := unused h m t p five
    have own : spare A L z = 3 := by simp [spare,five,mem_triple,four]
    have empty : neighborsIn A (triples L) z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y j
      obtain ⟨u,e⟩ := mem_neighbors.mp j
      have := mem_triple.mp u
      have := quad_neighbor h i (y := y) (mem_neighbors.mpr ⟨mem_univ _,e⟩)
      omega
    rw [empty,card_empty] at hold
    omega
  have size : (triples L).card = 6 := by have := count_triples small; omega
  refine ⟨size,?_⟩
  intro z j
  obtain ⟨five,big⟩ := (mem_filter.mp j).2
  have tri := mem_triple.mpr (show (L z).card = 3 by have := small z; omega)
  have own : spare A L z = 1 := by simp [spare,five,tri]
  have := unused h m t p five
  exact ⟨tri,by omega⟩

end Erdos151.MarkSums.Five128
