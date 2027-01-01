import MathProofs.Erdos151.RamseyPrice95Support
import MathProofs.Erdos151.RamseyFiveBlankEdges

/-! At twenty private vertices, the two bounds on the ordered
weight differ by at least one. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen WalkDeficit

variable {A : SimpleGraph Point} {L : Point → Label}

theorem private19_130 (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 5) : (once L).card ≤ 19 := by
  by_contra! high
  have n : (once L).card = 20 := by have := private130 h p long m low s t; omega
  have w : (∑ x, extra (L x).card) = 11 := by rw [extra_weight,s,t]
  have left := Price95.blanks h m low
  have right := Price95.upper h m low s t n
  have bound := five_blank_edges h t (by omega)
  have budget := p.budget h
  unfold RestorationBudget at budget
  have bonus := net_bonus h p long (n := 4) s (by decide)
  rw [show Nat.choose 4 2 = 6 by decide] at bonus
  omega

end Erdos151.MarkSums
