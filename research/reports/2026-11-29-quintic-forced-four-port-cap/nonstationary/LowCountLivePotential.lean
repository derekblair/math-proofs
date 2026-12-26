import Mathlib

namespace LowCountLivePotential
open Finset

variable {I J : Type*}

def weight (S : Finset I) (T : Finset J) (x : I → ℕ) (M : I → J → ℕ) :=
  ∑ i ∈ S, x i * ∑ j ∈ T, M i j

theorem live_weight_mono (S : Finset I) (T : Finset J) (x : I → ℕ) (M : I → J → ℕ)
    (hl : ∀ i ∈ S, 1 ≤ ∑ j ∈ T, M i j) : ∑ i ∈ S, x i ≤ weight S T x M := by
  unfold weight
  exact sum_le_sum fun i hi => by simpa using Nat.mul_le_mul_left (x i) (hl i hi)

theorem live_weight_strict (S : Finset I) (T : Finset J) (x : I → ℕ) (M : I → J → ℕ)
    (hl : ∀ i ∈ S, 1 ≤ ∑ j ∈ T, M i j)
    (h : ∃ i ∈ S, 0 < x i ∧ 1 < ∑ j ∈ T, M i j) :
    ∑ i ∈ S, x i < weight S T x M := by
  obtain ⟨i,hi,hx,hm⟩ := h
  unfold weight
  apply sum_lt_sum
  · intro a ha
    simpa using Nat.mul_le_mul_left (x a) (hl a ha)
  · exact ⟨i,hi,by simpa using Nat.mul_lt_mul_of_pos_left hm hx⟩

/-- Strict live-mass branching or strict width loss increases twice-live
mass minus live width. Expressed additively to avoid truncated subtraction. -/
theorem potential_step (q q' k k' : ℕ) (hq : q ≤ q')
    (hk : k' + q ≤ k + q')
    (step : q < q' ∨ k' < k) :
    2*q + k' + 1 ≤ 2*q' + k := by omega

theorem potential_chain (N : ℕ) (q k : ℕ → ℕ)
    (h : ∀ j < N, 2*q j + k (j+1) + 1 ≤ 2*q (j+1) + k j)
    (h0 : 1 ≤ q 0) (hk : k 0 ≤ q 0) (hN : 1 ≤ k N) :
    N + 2 ≤ 2*q N := by
  have main : ∀ j ≤ N, 2*q 0 + k j + j ≤ 2*q j + k 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have he := h j (by omega)
      have hi := ih (by omega)
      omega
  have he := main N le_rfl
  omega

#print axioms live_weight_mono
#print axioms live_weight_strict
#print axioms potential_chain
end LowCountLivePotential
