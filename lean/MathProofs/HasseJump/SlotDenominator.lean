import MathProofs.HasseJump.SlotEndpoints
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # A positive common denominator for the endpoint weights

Squaring each row's difference product allows the machine to use natural
distances. At a fixed row, one signed difference product still remains
after cancelling the denominator of the endpoint weight.
-/
namespace HasseJump.Clique.Slots.Packed
open Finset

def nodes (m i : ℕ) : ℚ := 1 + (i : ℚ) * (↑(2^m : ℕ) : ℚ)

theorem nodes_injective (m : ℕ) : Function.Injective (nodes m) := by
  intro i j h
  have pos : (0 : ℚ) < (↑(2^m : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < (2 : ℕ)^m from Nat.pow_pos (by decide))
  unfold nodes at h
  have e : (i : ℚ) = j := mul_right_cancel₀ pos.ne' (add_left_cancel h)
  exact Nat.cast_injective e

def squareRow (m d i : ℕ) : ℕ :=
  ∏ j ∈ (range (d+1)).erase i, (((i-j)+(j-i))*2^m)^2

def denom (m d : ℕ) : ℕ := ∏ i ∈ range (d+1), squareRow m d i

theorem squareRow_eq (m d i : ℕ) :
    (squareRow m d i : ℚ) = Grid.delta (nodes m) d i * Grid.delta (nodes m) d i := by
  unfold squareRow Grid.delta Grid.others
  rw [Nat.cast_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_add]
  unfold nodes
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring

theorem denom_pos (m d : ℕ) : 0 < denom m d := by
  unfold denom squareRow
  refine prod_pos fun i _ => prod_pos fun j hj => ?_
  have ne := (mem_erase.mp hj).1
  have pos : 0 < (i-j)+(j-i) := by omega
  exact Nat.pow_pos (Nat.mul_pos pos (Nat.pow_pos (by decide)))

private theorem row_le (m d t i : ℕ) (h : d ≤ t) (hi : i ∈ range (d+1)) :
    squareRow m d i ≤ ((2^(m+t+1))^2)^(d+1) := by
  calc
    squareRow m d i ≤ ∏ _j ∈ (range (d+1)).erase i, (2^(m+t+1))^2 := by
      unfold squareRow
      refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun j hj => ?_
      have il := mem_range.mp hi
      have jl := mem_range.mp (mem_erase.mp hj).2
      have pow : t+1 < 2^(t+1) := Nat.lt_two_pow_self
      have dist : (i-j)+(j-i) ≤ 2^(t+1) := by omega
      refine Nat.pow_le_pow_left ?_ 2
      refine (Nat.mul_le_mul_right (2^m) dist).trans_eq ?_
      rw [← pow_add,show t+1+m = m+t+1 by omega]
    _ ≤ _ := by
      rw [prod_const,card_erase_of_mem hi,card_range]
      exact Nat.pow_le_pow_right (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.sub_le _ _)

theorem denom_le (m d t : ℕ) (h : d ≤ t) :
    denom m d ≤ 2^(2*((d+1)^2)*(m+t+1)) := by
  calc
    denom m d ≤ ∏ _i ∈ range (d+1), ((2^(m+t+1))^2)^(d+1) := by
      unfold denom
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi => row_le m d t i h hi)
    _ = _ := by
      rw [prod_const,card_range,← pow_mul,← pow_mul,← pow_mul]
      congr 1
      ring

end HasseJump.Clique.Slots.Packed
