import MathProofs.Erdos151.RamseyLowLoad
import MathProofs.Erdos151.RamseyTripleBound

/-! Retain the surplus in the slope-nine vertex estimate. Every label
of size four costs six, and every degree-six triple costs two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen Heavy

variable {A : SimpleGraph Point} {L : Point → Label}

/-- A four-mark vertex has only unit-weight positive neighbors. -/
theorem four_at_twelve (h : Rows A L) (weight : (∑ x, extra (L x).card) = 12)
    {a : Point} (four : (L a).card = 4) :
    weighted A (fun x => extra (L x).card) < 72 := by
  let w := fun x => extra (L x).card
  let U := supportOf w
  have val : w a = 3 := by change (L a).card - 1 = 3; omega
  have i : a ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < w a by omega⟩
  have nine : (∑ x ∈ U.erase a, w x) = 9 := by
    have eq : (∑ x ∈ U, w x) = 12 := by
      refine Eq.trans (sum_subset (subset_univ U) ?_) weight
      intro x _ no
      exact Nat.eq_zero_of_not_pos fun p => no (mem_filter.mpr ⟨mem_univ _,p⟩)
    rw [← add_sum_erase _ _ i] at eq
    omega
  have small : load A w (U.erase a) a ≤ 5 := by
    have bound (x) (j : x ∈ neighborsIn A (U.erase a) a) : w x ≤ 1 := by
      have sz : (L a ∪ L x).card ≤ 6 := by simpa using card_le_univ (L a ∪ L x)
      rw [card_union_of_disjoint (h.apart _ _ (mem_neighbors.mp j).2)] at sz
      change (L x).card - 1 ≤ 1
      omega
    have up := sum_le_sum bound
    rw [sum_const,smul_eq_mul,mul_one] at up
    have le : (neighborsIn A (U.erase a) a).card ≤ (neighborsIn A univ a).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    have := h.degree a
    unfold load
    omega
  have upper := LowPairs.square h.thin.tf w (U.erase a)
  rw [nine] at upper
  change weighted A w < 72
  rw [← restrict_total]
  change total A w U U < 72
  rw [← insert_erase i,LowPairs.total_add (notMem_erase _ _),val]
  omega

set_option maxHeartbeats 1200000 in
theorem below_seven_charge (h : Rows A L) (weight : (∑ x, extra (L x).card) = 12) :
    weighted A (fun x => extra (L x).card) < 60 + 4 * (∑ x, extraCost A L x) := by
  by_contra! big
  have cap := weighted_bound h.thin.tf (fun x => extra (L x).card)
  rw [weight] at cap
  have budget : (∑ x, extraCost A L x) ≤ 3 := by omega
  have small (x) : (L x).card ≤ 3 := by
    by_contra! large
    have four : (L x).card = 4 := by
      have := h.degree x
      have := min_five h.thin x
      omega
    have cost := single_le_sum (f := extraCost A L) (fun _ _ => Nat.zero_le _) (mem_univ x)
    have val : extraCost A L x = 3 := by rw [extraCost,surcharge,four,if_pos rfl]
    have := four_at_twelve h weight four
    omega
  let w := fun x => extra (L x).card
  obtain ⟨T,sub,shape,size,low,deg,_,_⟩ := TripleWalks.support_profile h small weight
  have le := sum_le_sum_of_subset (f := extraCost A L) (subset_univ T)
  have up := TripleWalks.bound (q := extraCost A L) h.thin sub low deg size (le.trans budget)
  change 60 + 4 * (∑ x, extraCost A L x) ≤ weighted A w at big
  rw [← restrict_total,TripleWalks.expand A sub shape] at big
  omega

end Erdos151.MarkSums
