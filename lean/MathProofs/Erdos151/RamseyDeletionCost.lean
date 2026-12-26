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

private def neighborCost (i d : ℕ) := if i ≤ 2 then 7 - d else 0

private theorem deletion_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d + i ≤ 9 →
    12*d + 154 + 4*i + 8*zeroWt i + 4*(if i = 1 then 1 else 0) +
      6*(if i = 4 then 1 else 0) + 4*neighborCost i d ≤
    2 * DeepFloors.raised (33-d) + 2*(d*d) := by decide +kernel

private theorem neighbor_cost (h : Rows A L) :
    (quads L).card * (256 - mass A univ) ≤
      ∑ y, 2 * neighborCost (L y).card (neighborsIn A univ y).card := by
  apply quad_packing h
  intro x i
  have each (y) (j : y ∈ neighborsIn A univ x) :
      7 ≤ neighborCost (L y).card (neighborsIn A univ y).card + (neighborsIn A univ y).card := by
    rw [neighborCost,if_pos (quad_neighbor h i j)]
    omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,quad_degree h i,sum_add_distrib] at t
  have r := quad_rowsum h i
  unfold rowsum at r
  rw [← mul_sum]
  omega

/-- Here m is the residual degree sum. At 126 edges the bound is
2(s + 2t + p) + 7 max(0, s + 3t + 2p - 102) ≤ 154. -/
def DeletionPass (m t p s : ℕ) : Prop :=
  5236 + 4*s + 8*t + 4*p + (s + 3*t + 2*p - 102) * (6 + 2 * (256-m)) ≤ 22*m

set_option maxHeartbeats 800000 in
theorem deletion_pass (h : Rows A L) :
    DeletionPass (mass A univ) (blank L).card (once L).card (∑ x, (L x).card) := by
  have each (x : Point) (u : x ∈ univ) :
      12*(neighborsIn A univ x).card + 154 + 4*(L x).card + 8*zeroWt (L x).card +
        4*(if x ∈ once L then 1 else 0) + 6*(if (L x).card = 4 then 1 else 0) +
        4*neighborCost (L x).card (neighborsIn A univ x).card ≤
      mass A (dual A univ x) + 2*((neighborsIn A univ x).card * (neighborsIn A univ x).card) := by
    have size : 33 - (neighborsIn A univ x).card = (dual A univ x).card := by
      have t := dual_size (G := A) u
      rw [card_univ,Fintype.card_fin] at t
      omega
    have low := min_five h.thin x
    have cap := h.degree x
    have line := deletion_table (L x).card (by omega) _ (h.thin.deg u) low cap
    simp only [mem_once]
    rw [size] at line
    exact line.trans (Nat.add_le_add_right
      (DeepFloors.raised_floor h.thin (by simp) u) _)
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  rw [← rowsum_total] at total
  have split := sum_congr (s₁ := univ) rfl (fun _ u => h.thin.mass_split u)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at split
  have cost := neighbor_cost h
  rw [← mul_sum] at cost
  have count := quad_count h
  have le := Nat.mul_le_mul_right (6 + 2 * (256 - mass A univ)) (show
    (∑ x, (L x).card) + 3 * (blank L).card + 2 * (once L).card - 102 ≤
      (quads L).card by omega)
  rw [mul_add (quads L).card,Nat.mul_left_comm (quads L).card 2] at le
  unfold DeletionPass
  unfold quads mass at *
  omega

end Erdos151.MarkSums
