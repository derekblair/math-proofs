import MathProofs.Erdos151.RamseyFourDeficit

/-! Keep the surplus of the order-34 deletion line at degrees five
and six. In neighborhoods of four-mark vertices the surplus does
not pay for a label of size three or four, so it can be counted again
as a separate term in the lower bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

/-- Minimum surplus above the deletion line at a given degree. -/
def cutCost (d : ℕ) := DeepFloors.raised (33-d) + d*d - (6*d + 81)

theorem cut_budget (h : Rows A L) :
    2*(∑ x, cutCost (neighborsIn A univ x).card) + 5508 ≤ 22 * mass A univ := by
  have table : ∀ d ≤ 8, 5 ≤ d → 2*cutCost d + 12*d + 162 ≤
      2*DeepFloors.raised (33-d) + 2*(d*d) := by decide +kernel
  have each (x : Point) (u : x ∈ univ) :
      2*cutCost (neighborsIn A univ x).card + 12*(neighborsIn A univ x).card + 162 ≤
      mass A (dual A univ x) + 2*((neighborsIn A univ x).card * (neighborsIn A univ x).card) := by
    have size : 33 - (neighborsIn A univ x).card = (dual A univ x).card := by
      have t := dual_size (G := A) u
      rw [card_univ,Fintype.card_fin] at t
      omega
    have line := table _ (h.thin.deg u) (min_five h.thin x)
    rw [size] at line
    exact line.trans (Nat.add_le_add_right
      (DeepFloors.raised_floor h.thin (by simp) u) _)
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  rw [← rowsum_total] at total
  have split := sum_congr (s₁ := univ) rfl (fun _ u => h.thin.mass_split u)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at split
  unfold mass at *
  omega

private theorem deletion_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d + i ≤ 9 →
    4*i + 8*zeroWt i + 4*(if i = 1 then 1 else 0) +
      6*(if i = 4 then 1 else 0) + 4*smallDeficit 7 i d ≤
    2*cutCost d + 8 := by decide +kernel

/-- Here m is the residual degree sum. At 126 edges the bound is
2(s + 2t + p) + 7 max(0, s + 3t + 2p - 102) ≤ 154. -/
def DeletionPass (m t p s : ℕ) : Prop :=
  5236 + 4*s + 8*t + 4*p + (s + 3*t + 2*p - 102) * (6 + 2 * (256-m)) ≤ 22*m

set_option maxHeartbeats 800000 in
theorem deletion_charge (h : Rows A L) :
    5236 + 4*(∑ x, (L x).card) + 8*(blank L).card + 4*(once L).card +
      (quads L).card * (6 + 2 * (256 - mass A univ)) ≤ 22 * mass A univ := by
  have each (x : Point) (u : x ∈ univ) :
      4*(L x).card + 8*zeroWt (L x).card +
        4*(if x ∈ once L then 1 else 0) + 6*(if (L x).card = 4 then 1 else 0) +
        4*smallDeficit 7 (L x).card (neighborsIn A univ x).card ≤
      2*cutCost (neighborsIn A univ x).card + 8 := by
    have low := min_five h.thin x
    have cap := h.degree x
    simp only [mem_once]
    exact deletion_table (L x).card (by omega) _ (h.thin.deg u) low cap
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have budget := cut_budget h
  have cost := quad_deficit h 7
  change (quads L).card * (256 - mass A univ) ≤ _ at cost
  rw [mul_add (quads L).card,Nat.mul_left_comm (quads L).card 2]
  unfold quads mass at *
  omega

theorem deletion_pass (h : Rows A L) :
    DeletionPass (mass A univ) (blank L).card (once L).card (∑ x, (L x).card) := by
  have count := quad_count h
  have le := Nat.mul_le_mul_right (6 + 2 * (256 - mass A univ)) (show
    (∑ x, (L x).card) + 3 * (blank L).card + 2 * (once L).card - 102 ≤
      (quads L).card by omega)
  exact (Nat.add_le_add_left le _).trans (deletion_charge h)

end Erdos151.MarkSums
