import MathProofs.Erdos151.RamseyEnd132Sides
import MathProofs.Erdos151.RamseyEndpointGainTests
import MathProofs.Erdos151.RamseyRowBonus

/-! At 132 edges and 39 incidences, three blanks and six full
private groups give a triple of degree six. The restored pairs
then require more weight than the six doubles can supply. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem End132.full_weight (h : Rows A L)
    (t : (blank L).card = 3) (n : (once L).card = 24) (s : (∑ x, (L x).card) = 39) :
    weighted A (fun x => extra (L x).card) ≤ 24 ∧ ∃ x, (L x).card = 3 := by
  let U := supportOf fun x => extra (L x).card
  have size : U.card = 7 := by unfold U; rw [LowPairs.extra_support,t,n]
  have weight : (∑ x, extra (L x).card) = 8 := by rw [extra_weight,s,t]
  have small (x) : (L x).card ≤ 3 := by have := label_limit L x; omega
  obtain ⟨T,sub,shape,count,_,_,_,three⟩ := support_profile h small weight
  change U.card + T.card = 8 at count
  have one : T.card = 1 := by omega
  obtain ⟨x,eq⟩ := card_eq_one.mp one
  have j : x ∈ T := by rw [eq]; simp
  refine ⟨?_,x,three x j⟩
  let D := U \ T
  have six : D.card = 6 := by unfold D; rw [card_sdiff_of_subset sub,size,one]
  have two (z) (m : z ∈ D) : (L z).card = 2 := by
    obtain ⟨i,out⟩ := mem_sdiff.mp m
    have a := shape z i
    rw [if_neg out] at a
    unfold extra at a
    omega
  have slots := triple_slots h sub shape (three x j)
  have bound := private_bound h (L x)
  rw [three x j] at bound
  have := private_split L (L x)
  have same : links A T U = (neighborsIn A D x).card := by
    have split := links_split (G := A) (U := T) (show Disjoint (U \ T) T from sdiff_disjoint)
    have zero : mass A T = 0 := by
      rw [eq]
      exact links_independent (ActiveCuts.one_independent A x)
    rw [sdiff_union_of_subset sub,links_self,zero,add_zero] at split
    unfold D
    rw [split,eq,links,sum_singleton]
  have left : links A T U = (neighborsIn A U x).card := by rw [eq,links,sum_singleton]
  rw [← Heavy.restrict_total,split_weight A sub shape,same]
  exact End132.double_bound h n six two (three x j) (by omega)

theorem no_full132 (h : Rows A L) (long : ∀ a, 6 ≤ (row L a).card)
    (degree : DegreeBudget A L 132) (p : PairFloors A L) (t : (blank L).card = 3)
    (n : (once L).card = 24) (s : (∑ x, (L x).card) = 39) : False := by
  obtain ⟨cap,x,three⟩ := End132.full_weight h t n s
  have total : 2*132 + (∑ z, (L z).card) + (blank L).card = 306 := by omega
  have d : (neighborsIn A univ x).card + max 1 (L x).card = 9 := degree.2.2 total x
  have six : (neighborsIn A univ x).card = 6 := by omega
  have paid : 2 ≤ gains A L := by
    have cost := single_le_sum (s := univ)
      (f := fun z => gain (L z).card (neighborsIn A univ z).card)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    rw [three,six,show gain 3 6 = 2 by decide] at cost
    exact cost
  have blankCap := LowPairs.mass_bound h.thin.tf (blank L)
  rw [t] at blankCap
  have budget := p.budget h
  unfold RestorationBudget at budget
  have bonus := net_bonus h p long (n := 3) s (by decide)
  rw [show Nat.choose 3 2 = 3 by decide] at bonus
  omega

end Erdos151.MarkSums
