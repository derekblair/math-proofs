import MathProofs.Erdos151.RamseyEnd132
import MathProofs.Erdos151.RamseyThree127
import MathProofs.Erdos151.RamseyEnd132Twelve

/-! A blank without positive neighbors requires a lost degree
nearby through 129 edges. Three blanks cannot all be paid for by
the one unit available at 39 incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem cheap39 (h : Rows A L) (p : PairFloors A L) (long : ∀ a, 6 ≤ (row L a).card)
    (t : (blank L).card = 3) (s : (∑ x, (L x).card) = 39) :
    gains A L + blankLoad A L ≤ 1 := by
  obtain ⟨lo,hi⟩ := h.singleton_count
  have need : weighted A (fun x => extra (L x).card) ≤ 24 := by
    rcases (show (once L).card = 23 ∨ (once L).card = 24 by omega) with u|u
    · exact eight_double_weight h (by omega) (by omega) (by omega)
    exact (End132.full_weight h t u s).1
  have blankCap := LowPairs.mass_bound h.thin.tf (blank L)
  rw [t] at blankCap
  have budget := p.budget h
  unfold RestorationBudget at budget
  have bonus := net_bonus h p long (n := 3) s (by decide)
  rw [show Nat.choose 3 2 = 3 by decide] at bonus
  omega

private theorem eight_table : ∀ i ≤ 1, ∀ d ≤ 8, gain i d ≤ 2 → d = 8 := by decide +kernel

theorem eight_at39 (h : Rows A L) (cost : gains A L ≤ 2) (x : Point)
    (small : (L x).card ≤ 1) : (neighborsIn A univ x).card = 8 := by
  have upper := single_le_sum (s := univ)
    (f := fun z => gain (L z).card (neighborsIn A univ z).card)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  exact eight_table _ small _ (h.thin.deg (mem_univ x)) (upper.trans cost)

theorem forty_through129 (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ ≤ 258)
    (s : (∑ x, (L x).card) = 39) (few : (blank L).card ≤ 3) : False := by
  obtain ⟨lo,hi⟩ := h.singleton_count
  have t : (blank L).card = 3 := by omega
  have cost := cheap39 h p long t s
  have paid := eight_at39 h (by omega)
  have each (x) (i : x ∈ blank L) : 1 ≤ ∑ y ∈ neighborsIn A univ x, extra (L y).card := by
    have eight := paid x (by have := (mem_filter.mp i).2; omega)
    have sz := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin] at sz
    have cut := h.thin.cut25_at_seven (mem_univ x) (by omega) (by omega)
    by_contra! low
    have high (y) (j : y ∈ neighborsIn A univ x) : (neighborsIn A univ y).card = 8 := by
      have one := single_le_sum (f := fun z => extra (L z).card)
        (fun _ _ => Nat.zero_le _) j
      exact paid y (by unfold extra at one low; omega)
    have total := sum_congr rfl high
    rw [sum_const,smul_eq_mul,eight,← rowsum] at total
    have := h.thin.mass_split (mem_univ x)
    omega
  have := sum_le_sum each
  rw [sum_const,smul_eq_mul,t,TripleWalks.by_middle] at this
  unfold blankLoad at cost
  omega

end Erdos151.MarkSums
