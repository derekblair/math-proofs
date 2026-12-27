import MathProofs.Erdos151.RamseyOutsideIncidence
import MathProofs.Erdos151.RamseyTripleWalks

/-! Refine the outside-incidence bound on a set of vertices of
degree at most seven. Keep the deficit at each internal neighbor
and the slack on rows of internal degree below four. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.InternalReserve

variable {A : SimpleGraph Point} {U : Finset Point}

def deficit (A : SimpleGraph Point) (x : Point) :=
  7 - (neighborsIn A univ x).card

def shortage (A : SimpleGraph Point) (U : Finset Point) (x : Point) :=
  4 - (neighborsIn A U x).card

private theorem line (n : ℕ) (small : n ≤ 7) :
    cutoff (8-n) + n*7 + 7*n + 3*(4-n) ≤ n*n + 54 := by
  interval_cases n <;> decide

private theorem row (h : Thin A univ 8)
    (low : ∀ x ∈ U, (neighborsIn A univ x).card ≤ 7) (v) (m : v ∈ U) :
    rowsum A U v + 7 * (neighborsIn A U v).card +
        (∑ x ∈ neighborsIn A U v, deficit A x) + 3 * shortage A U v ≤
      (neighborsIn A U v).card * (neighborsIn A U v).card + (U.card + 19) := by
  have contacts := h.outside_incidence (by omega) (subset_univ U)
    (show neighborsIn A U v ⊆ U from filter_subset _ _)
    (neighbors_independent (h.restrict (subset_univ U)).tf m)
  rw [card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin] at contacts
  have each (x) (i : x ∈ neighborsIn A U v) :
      (neighborsIn A (univ \ U) x).card + (neighborsIn A U x).card + deficit A x = 7 := by
    have split := links_split (G := A) (U := {x})
      (show Disjoint (univ \ U) U from sdiff_disjoint)
    rw [sdiff_union_of_subset (subset_univ U)] at split
    simp only [links,sum_singleton] at split
    have := low x (mem_neighbors.mp i).1
    unfold deficit
    omega
  have total := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at total
  have small : (neighborsIn A U v).card ≤ 7 :=
    (card_le_card (filter_subset_filter (A.Adj v) (subset_univ U))).trans (low v m)
  have := line _ small
  unfold rowsum shortage
  omega

theorem budget (h : Thin A univ 8)
    (low : ∀ x ∈ U, (neighborsIn A univ x).card ≤ 7) :
    7 * mass A U + (∑ x ∈ U, (neighborsIn A U x).card * deficit A x) +
        3 * (∑ x ∈ U, shortage A U x) ≤ U.card * (U.card + 19) := by
  have total := sum_le_sum (row h low)
  simp only [sum_add_distrib,rowsum_total,TripleWalks.by_middle,← mul_sum,
    sum_const,smul_eq_mul] at total
  unfold mass
  omega

end Erdos151.MarkSums.InternalReserve
