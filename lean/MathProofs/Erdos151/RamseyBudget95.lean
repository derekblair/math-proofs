import MathProofs.Erdos151.RamseyPair95
import MathProofs.Erdos151.RamseyPrice95Zero

/-! Sum the gains at equality in the blank bound. With five
blanks and only double labels the net gain must be below twelve. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem Floors95.total (p : Floors95 A L) :
    18 * (∑ x, copies (L x).card) + 2 * (∑ K ∈ pairs, bonus95 L K) ≤
      edgeTotal A L + 2 * (∑ x, copies (L x).card * (L x).card) + 3720 +
        2 * (∑ K ∈ pairs, pairLoss L K) := by
  have one (K) (i : K ∈ pairs) :
      18 * (∑ _x ∈ Frozen.inside L (univ \ K), 1) + 2 * bonus95 L K ≤
        mass A (Frozen.inside L (univ \ K)) +
          2 * (∑ x ∈ Frozen.inside L (univ \ K), (L x).card) + 248 + 2 * pairLoss L K := by
    have bound := p K i
    unfold restoredOrder at bound
    rw [sum_const,smul_eq_mul,mul_one]
    omega
  have total := sum_le_sum one
  simp only [sum_add_distrib,← mul_sum,count_edges,count_vertices] at total
  have n : pairs.card = 15 := by rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]
  simpa only [sum_const,smul_eq_mul,n,mul_one] using total

def Budget95 (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  1040 + 18 * (blank L).card +
      2 * (gains A L + (∑ K ∈ pairs, bonus95 L K) + blankLoad A L) ≤
    28 * (∑ x, (L x).card) + weighted A (fun x => extra (L x).card) +
      mass A (blank L) + 2 * (∑ K ∈ pairs, pairLoss L K)

theorem Floors95.budget (p : Floors95 A L) (h : Rows A L) :
    Budget95 A L := by
  have := p.total
  have := gain_fee h
  have := exact_ledger h
  have := blank_load_sum A L
  unfold Budget95
  omega

open WalkDeficit

theorem Floors95.limit (q : Floors95 A L) (h : Rows A L)
    (m : mass A univ = 260) (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 5) (p : (once L).card = 18) :
    (∑ K ∈ pairs, bonus95 L K) < 12 + ∑ K ∈ pairs, pairLoss L K := by
  by_contra! high
  have bound := LowPairs.mass_bound h.thin.tf (blank L)
  rw [t] at bound
  have budget := q.budget h
  unfold Budget95 at budget
  have left := Price95.blanks h m low
  rw [extra_weight,s] at left
  exact no18_130 h m low s t p (by omega)

end Erdos151.MarkSums
