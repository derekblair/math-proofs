import MathProofs.Erdos151.RamseyPrice95One

/-! With no triples or larger labels, the one spare degree
costs at least three units after reversing the positive contacts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen WalkDeficit Loss129 TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

set_option maxHeartbeats 600000 in
private theorem Price95.zero_cost : ∀ i ≤ 2, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    ∀ n ≤ 8, 1 ≤ n →
    n*extra i + d*(8-d) + 4*d ≤ n*(8-d) + 2*gain i d + 3*extra i + 32 := by
  decide +kernel

theorem no18_130 (h : Rows A L) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 5) (p : (once L).card = 18)
    (need : 36 + 2*gains A L ≤ weighted A (fun x => extra (L x).card)) : False := by
  have w : (∑ x, extra (L x).card) = 11 := by rw [extra_weight,s,t]
  have size : (positives L).card = 11 := by rw [positives,LowPairs.extra_support,t,p]
  have small := small_labels (L := L) (by omega)
  have each (x : Point) (i : x ∈ univ) :
      (neighborsIn A (positives L) x).card * extra (L x).card +
        (neighborsIn A univ x).card * loss A x + 4*(neighborsIn A univ x).card ≤
      (neighborsIn A (positives L) x).card * loss A x +
        2*gain (L x).card (neighborsIn A univ x).card + 3*extra (L x).card + 32 := by
    have hi := (card_le_card (filter_subset_filter _ (subset_univ (positives L)) :
      neighborsIn A (positives L) x ⊆ neighborsIn A univ x)).trans (h.thin.deg i)
    exact Price95.zero_cost _ (small x) _ (h.thin.deg i) (min_five h.thin x)
      (h.degree x) _ hi (Price95.contacts h m low w x).1
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,w,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have outside := sum_le_sum (s := univ \ positives L) fun x _ => low x
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,size] at outside
  have split := sum_sdiff (f := fun x => ∑ y ∈ neighborsIn A univ x, loss A y)
    (subset_univ (positives L))
  rw [TripleWalks.by_middle A univ (positives L), TripleWalks.by_middle A univ univ] at split
  have count := SixBlanks.count_large h
  have none := card_eq_zero.mp (show (triples L).card = 0 by omega)
  have cap := weighted_split h
  rw [TripleWalks.by_middle,none] at cap
  simp only [links,mass,sum_empty] at cap
  unfold mass at m
  unfold gains at need
  omega

end Erdos151.MarkSums
