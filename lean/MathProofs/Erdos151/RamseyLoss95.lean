import MathProofs.Erdos151.RamseyCopy67Bridge

/-! Capping each contribution at two preserves a lower bound
of two on every neighborhood. A five then costs eleven units. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen WalkDeficit TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

def fiveSet95 (A : SimpleGraph Point) :=
  univ.filter fun x => (neighborsIn A univ x).card = 5

theorem capped130 (h : Thin A univ 8) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y) :
    11*(fiveSet95 A).card + 2*(sixes A).card ≤ 16 := by
  let w := fun x => min 2 (loss A x)
  have need (x : Point) (_ : x ∈ univ) : 2 ≤ ∑ y ∈ neighborsIn A univ x, w y := by
    by_cases big : ∃ y ∈ neighborsIn A univ x, 2 ≤ loss A y
    · obtain ⟨y,i,b⟩ := big
      have eq : w y = 2 := min_eq_left b
      have one := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) i
      rwa [eq] at one
    push Not at big
    have eq := sum_congr (s₁ := neighborsIn A univ x) rfl fun y i =>
      (show w y = loss A y from min_eq_right (big y i).le)
    rw [eq]
    exact low x
  have all := sum_le_sum need
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,TripleWalks.by_middle] at all
  have line : ∀ d ≤ 8, 5 ≤ d →
      d * min 2 (8-d) + 7*d + 11*(if d = 5 then 1 else 0) +
        2*(if d = 6 then 1 else 0) = 56 := by decide
  have total := sum_congr (s₁ := univ) rfl fun x i =>
    line _ (h.deg i) (min_five h x)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at total
  unfold w loss at all
  unfold mass at m
  unfold fiveSet95 sixes
  omega

theorem excess130 (h : Rows A L) :
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≤
      68 + 2*(fiveSet95 A).card + (sixes A).card := by
  have each (x : Point) (_ : x ∈ univ) :
      (L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0) ≤
      2 + 2*(if (neighborsIn A univ x).card = 5 then 1 else 0) +
        (if (neighborsIn A univ x).card = 6 then 1 else 0) := by
    have := h.degree x
    have := min_five h.thin x
    simp only [mem_once,zeroWt]
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  exact total

end Erdos151.MarkSums
