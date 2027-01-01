import MathProofs.Erdos151.RamseyQuadSlots
import MathProofs.Erdos151.RamseyTripleNeighbors

/-! After deleting a four-mark vertex its five neighbors must
pay the deletion deficit from double labels or unused degrees.
The count includes the actual doubles, even for mixed profiles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem exact_doubles (h : Rows A L) :
    (∑ z, (L z).card) + 3*(blank L).card + 2*(once L).card + (twice L).card =
      102 + (quads L).card := by
  have each (z : Point) (_ : z ∈ univ) :
      (L z).card + 3*zeroWt (L z).card + 2*(if z ∈ once L then 1 else 0) +
        (if z ∈ twice L then 1 else 0) = 3 + if z ∈ quads L then 1 else 0 := by
    have := h.degree z
    have := min_five h.thin z
    simp only [mem_once,zeroWt,twice,quads,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have total := sum_congr (s₁ := univ) rfl each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  exact total

theorem quad_shortfall (h : Rows A L) (i : x ∈ quads L) :
    mass A univ + 2*(∑ z, (L z).card) + 2*(blank L).card ≤
      346 + 2*(neighborsIn A (twice L) x).card := by
  let N := neighborsIn A univ x
  let cost := fun z => (neighborsIn A univ z).card + (L z).card + zeroWt (L z).card
  have inside (z) (j : z ∈ N) :
      cost z ≤ (neighborsIn A univ z).card + 1 + if z ∈ twice L then 1 else 0 := by
    have := quad_neighbor h i j
    simp only [cost,zeroWt,twice,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have outside (z) (_ : z ∈ univ \ N) : cost z ≤ 9 := by
    have := h.degree z
    have := h.thin.deg (mem_univ z)
    simp only [cost,zeroWt]
    split <;> omega
  have size : N.card = 5 := quad_degree h i
  have filt : N.filter (· ∈ twice L) = neighborsIn A (twice L) x := by
    ext z
    simp only [N,mem_neighbors,mem_filter,mem_univ,true_and,and_comm]
  have a := sum_le_sum inside
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,size,← card_filter,filt] at a
  have b := sum_le_sum outside
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,size] at b
  have all := sum_sdiff (f := cost) (subset_univ N)
  have total : (∑ z, cost z) = mass A univ + (∑ z, (L z).card) + (blank L).card := by
    simp only [cost,sum_add_distrib,empty_weight,mass]
  rw [total] at all
  have r := quad_rowsum h i
  change 186 + 2*(∑ z ∈ N, (neighborsIn A univ z).card) ≤ mass A univ at r
  omega

theorem quad_labels (h : Rows A L) (i : x ∈ quads L) {y : Point}
    (j : y ∈ neighborsIn A (twice L) x) : L y = other (L x) := by
  obtain ⟨m,e⟩ := mem_neighbors.mp j
  have sub : L y ⊆ other (L x) := fun _ u =>
    mem_other.mpr fun v => disjoint_left.mp (h.apart _ _ e) v u
  apply eq_of_subset_of_card_le sub
  rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    (mem_filter.mp i).2,(mem_filter.mp m).2] <;> omega

end Erdos151.MarkSums.TripleBlocks
