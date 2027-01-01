import MathProofs.Erdos151.RamseyFloor127
import MathProofs.Erdos151.RamseyWalkBalance

/-! A line of slope twelve at 127 edges. Each six costs one unit,
and one more unless its cut has exactly 83 edges. A five costs six.
A degree-eight cut at 65 edges would refund one unit. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point}

def refund (A : SimpleGraph Point) (x : Point) : Prop :=
  (neighborsIn A univ x).card = 8 ∧ mass A (dual A univ x) = 130

set_option maxHeartbeats 1000000 in
theorem line65 (h : Thin A univ 8) (x : Point) :
    12*(neighborsIn A univ x).card + 164 + 2*(if x ∈ low A then 1 else 0) +
      8*(if (neighborsIn A univ x).card = 5 then 1 else 0) + 2*bonus A x ≤
    mass A (dual A univ x) + 2*((neighborsIn A univ x).card * (neighborsIn A univ x).card) +
      2*(if refund A x then 1 else 0) := by
  have i := mem_univ x
  have size := dual_size (G := A) i
  rw [card_univ,Fintype.card_fin] at size
  have bound := DeepFloors.raised_floor h (by simp) i
  obtain ⟨_,even⟩ := mass_even A (dual A univ x)
  have a := min_five h x
  have b := h.deg i
  simp only [mem_low,bonus,tight,refund]
  rcases (show (neighborsIn A univ x).card = 5 ∨ (neighborsIn A univ x).card = 6 ∨
      (neighborsIn A univ x).card = 7 ∨ (neighborsIn A univ x).card = 8 by omega) with d|d|d|d
  · rw [show (dual A univ x).card = 28 by omega,show DeepFloors.raised 28 = 93 by decide] at bound
    rw [d]
    split_ifs <;> omega
  · rw [show (dual A univ x).card = 27 by omega,show DeepFloors.raised 27 = 83 by decide] at bound
    rw [d]
    split_ifs <;> omega
  · have := h.cut26_at_six i (by omega) (by omega)
    rw [d]
    split_ifs <;> omega
  rw [show (dual A univ x).card = 25 by omega,show DeepFloors.raised 25 = 65 by decide] at bound
  rw [d]
  split_ifs <;> omega

theorem budget65 (h : Thin A univ 8) (m : mass A univ = 254) :
    (low A).card + 4*(univ.filter fun x => (neighborsIn A univ x).card = 5).card +
      (∑ x, bonus A x) ≤ 6 + (univ.filter (refund A)).card := by
  have total := sum_le_sum (s := univ) fun x _ => line65 h x
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter,
    filter_mem_eq_inter,univ_inter,card_univ,Fintype.card_fin] at total
  rw [← rowsum_total] at total
  have eq := sum_congr (s₁ := univ) rfl fun _ i => h.mass_split i
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,m] at eq
  unfold mass at m
  omega

end Erdos151.MarkSums.WalkDeficit
