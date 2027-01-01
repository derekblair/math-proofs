import MathProofs.Erdos151.RamseyRowBonus
import MathProofs.Erdos151.RamseyWalkDeficit

/-! At 130 edges, if each neighborhood carries at least two
units of loss, reverse the neighbor sums to pay for the excess
above double labels. At forty incidences and five blanks this
leaves at most twenty private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen WalkDeficit

variable {A : SimpleGraph Point} {L : Point → Label}

namespace Price95

private theorem cost : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    8*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) +
      2*(d*(8-d)) + 10*d + (if i = 4 then 3 else 0) ≤
    4*extra i + 96 + 2*gain i d := by decide +kernel

private theorem product {i z u : ℕ} (hi : i ≤ 4) (low : 2 ≤ u)
    (le : z ≤ u) (quad : i = 4 → z ≤ 5) :
    extra i * z + 4 ≤ 2*extra i + 2*u + (if i = 4 then 3 else 0) := by
  by_cases four : i = 4
  · have := quad four
    rw [four,if_pos rfl,show extra 4 = 3 by decide]
    omega
  rw [if_neg four]
  rcases (show extra i = 0 ∨ extra i = 1 ∨ extra i = 2 by unfold extra; omega)
      with e|e|e <;> rw [e] <;> omega

theorem weight (h : Rows A L) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y) :
    weighted A (fun x => extra (L x).card) +
        8*((∑ x, (L x).card) + 2*(blank L).card + (once L).card) ≤
      6*(∑ x, extra (L x).card) + 528 + 2*gains A L := by
  have each (x : Point) (i : x ∈ univ) :
      extra (L x).card * (∑ y ∈ neighborsIn A univ x, extra (L y).card) +
        8*((L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0)) +
        2*((neighborsIn A univ x).card * loss A x) + 10*(neighborsIn A univ x).card ≤
      6*extra (L x).card + 2*(∑ y ∈ neighborsIn A univ x, loss A y) +
        92 + 2*gain (L x).card (neighborsIn A univ x).card := by
    have lo := min_five h.thin x
    have hi := h.degree x
    have cap : (L x).card ≤ 4 := by omega
    have le := sum_le_sum (s := neighborsIn A univ x) fun y _ =>
      (show extra (L y).card ≤ loss A y by have := h.degree y; unfold extra loss; omega)
    have bound := product cap (low x) le (by
      intro four
      have q : x ∈ quads L := mem_filter.mpr ⟨i,four⟩
      have total := sum_le_sum (s := neighborsIn A univ x) fun y j =>
        (show extra (L y).card ≤ 1 by have := quad_neighbor h q j; unfold extra; omega)
      rwa [sum_const,smul_eq_mul,quad_degree h q,mul_one] at total)
    have charge := cost _ cap _ (h.thin.deg i) lo hi
    simp only [mem_once]
    rw [show loss A x = 8 - (neighborsIn A univ x).card from rfl]
    omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  rw [TripleWalks.by_middle A univ univ (loss A)] at total
  unfold mass at m
  simp only [weighted,← mul_sum,gains]
  omega

private theorem spare {n d q : ℕ} (few : n ≤ 3) (cap : d+q ≤ 8) :
    n*(8-d) + 3*q + 3*d ≤ n*q + 24 := by
  interval_cases n <;> omega

theorem blanks (h : Rows A L) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y) :
    2*(blank L).card + 3*(∑ x, extra (L x).card) ≤ 36 + blankLoad A L := by
  have lower := sum_le_sum (s := blank L) fun x _ => low x
  rw [sum_const,smul_eq_mul,TripleWalks.by_middle] at lower
  have each (y) (i : y ∈ (univ : Finset Point)) :
      (neighborsIn A (blank L) y).card * loss A y + 3*extra (L y).card +
        3*(neighborsIn A univ y).card ≤
        (neighborsIn A (blank L) y).card * extra (L y).card + 24 := by
    have few : (neighborsIn A (blank L) y).card ≤ 3 :=
      h.blanks.cap _ (filter_subset _ _) ((neighbors_independent h.thin.tf i).subset
        (filter_subset_filter _ (subset_univ _)))
    have := h.thin.deg i
    have := h.degree y
    exact spare few (d := (neighborsIn A univ y).card) (q := extra (L y).card)
      (by unfold extra; omega)
  have all := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at all
  unfold mass at m
  unfold blankLoad
  omega

end Price95

theorem private130 (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 5) : (once L).card ≤ 20 := by
  have left := Price95.blanks h m low
  have right := Price95.weight h m low
  rw [extra_weight,s] at left right
  have bound := LowPairs.mass_bound h.thin.tf (blank L)
  rw [t] at bound
  have budget := p.budget h
  unfold RestorationBudget at budget
  have bonus := net_bonus h p long (n := 4) s (by decide)
  rw [show Nat.choose 4 2 = 6 by decide] at bonus
  omega

end Erdos151.MarkSums
