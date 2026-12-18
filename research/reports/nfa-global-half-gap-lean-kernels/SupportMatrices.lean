import Mathlib

namespace GlobalGapMatrix
open Finset Matrix

set_option linter.unusedSectionVars false
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem single_product_le (A B : Matrix Q Q ℕ) (i j k : Q) :
    A i j * B j k ≤ (A*B) i k := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun x => A i x * B x k) (fun _ _ => Nat.zero_le _) (mem_univ j)

theorem support_multiplication (A B : Matrix Q Q ℕ) (i k : Q) :
    0 < (A*B) i k ↔ ∃ j, 0 < A i j ∧ 0 < B j k := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hzero : ∀ j : Q, A i j * B j k = 0 := by
      intro j
      by_cases hAj : A i j = 0
      · simp [hAj]
      · have hBj : B j k = 0 := Nat.eq_zero_of_le_zero (hn j (Nat.pos_of_ne_zero hAj))
        simp [hBj]
    rw [Matrix.mul_apply] at h
    simp [hzero] at h
  · rintro ⟨j, hA, hB⟩
    exact lt_of_lt_of_le (Nat.mul_pos hA hB) (single_product_le A B i j k)

theorem iterated_diagonal (A : Matrix Q Q ℕ) (i : Q) (a : ℕ) (ha : a ≤ A i i) (t : ℕ) :
    a^t ≤ (A^t) i i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (Nat.mul_le_mul ih ha) (single_product_le (A^t) A i i i)

theorem return_walk_pumps
    (access outward backward exit : Matrix Q Q ℕ) (p q s t : Q)
    (ha : 0 < access s p) (he : 0 < exit p t)
    (h₁ : 2 ≤ outward p q) (h₂ : 0 < backward q p) (n : ℕ) :
    2^n ≤ (access * (outward * backward)^n * exit) s t := by
  have hh : 2 ≤ (outward*backward) p p :=
    le_trans (by simpa using Nat.mul_le_mul h₁ h₂) (single_product_le outward backward p q p)
  have hb := iterated_diagonal (outward*backward) p 2 hh n
  have hs : 2^n ≤ (access*(outward*backward)^n) s p := by
    calc
      2^n ≤ access s p * ((outward*backward)^n) p p := by
        simpa using Nat.mul_le_mul ha hb
      _ ≤ _ := single_product_le _ _ s p p
  calc
    2^n ≤ (access*(outward*backward)^n) s p * exit p t := by
      simpa using Nat.mul_le_mul hs he
    _ ≤ _ := single_product_le _ _ s p t

/-- A bounded replacement of a prefix with the same Boolean support
dominates the count by a constant after any fixed suffix. -/
theorem replace_prefix (A B W : Matrix Q Q ℕ) (K : ℕ)
    (hs : ∀ i j, 0 < A i j ↔ 0 < B i j)
    (hK : ∀ i j, A i j ≤ K) (i k : Q) :
    (A*W) i k ≤ K*(B*W) i k := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  by_cases h : A i j = 0
  · simp [h]
  · have hb := (hs i j).1 (Nat.pos_of_ne_zero h)
    exact le_trans (hK i j) (by simpa using (Nat.mul_le_mul_left K hb))

theorem no_uniform_exponential_bound (d : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ¬ ∀ n : ℕ, (2:ℝ)^n ≤ C*((n:ℝ)+1)^d := by
  intro h
  let L := C * (2:ℝ)^d
  have hL : 0 ≤ L := by positivity
  have hp : 0 < 1/(L+1) := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt d (show (1:ℝ)<2 by norm_num)).eventually
      (gt_mem_nhds hp))
  let m := max n 1
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (le_max_right n 1)
  have hu : (2:ℝ)^m ≤ L * (m:ℝ)^d := by
    refine (h m).trans ?_
    dsimp [L]
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) d) hC
  have hpow : 0 < (2:ℝ)^m := by positivity
  have ht : (m:ℝ)^d*(L+1) < (2:ℝ)^m := by
    have hh : (m:ℝ)^d/(2:ℝ)^m < 1/(L+1) := hn m (le_max_left n 1)
    have pos : 0 < L+1 := by positivity
    have H := (div_lt_div_iff₀ hpow pos).mp hh
    simpa only [one_mul] using H
  have hm0 : 0 ≤ (m:ℝ)^d := by positivity
  nlinarith

#print axioms replace_prefix
#print axioms no_uniform_exponential_bound
#print axioms support_multiplication
#print axioms iterated_diagonal
#print axioms return_walk_pumps
end GlobalGapMatrix
