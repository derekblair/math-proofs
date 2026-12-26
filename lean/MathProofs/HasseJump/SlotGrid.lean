import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Extracting coefficients from values on a grid

Build the weights for a linear functional on monomials by eliminating
the last node. The recursive call uses one fewer node. All divisions
are by nonzero differences when the nodes are distinct.
-/

namespace HasseJump.Clique.Slots.Grid
open Finset

def weights (x : ℕ → ℚ) : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, w => fun _ => w 0
  | n+1, w =>
    let b := weights x n (fun m => w (m+1) - x (n+1) * w m)
    let a := fun i => b i / (x i - x (n+1))
    fun i => if i = n+1 then w 0 - ∑ j ∈ range (n+1), a j else a i

def applyGrid (x : ℕ → ℚ) (n : ℕ) (w f : ℕ → ℚ) :=
  ∑ i ∈ range (n+1), weights x n w i * f i

theorem power {x : ℕ → ℚ} (inj : Function.Injective x) (n : ℕ) (w : ℕ → ℚ)
    {m : ℕ} (hm : m ≤ n) :
    applyGrid x n w (fun i => x i ^ m) = w m := by
  induction n generalizing w m with
  | zero =>
    have e : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [applyGrid,weights,e]
  | succ n ih =>
    let l := n+1
    let d := fun k => w (k+1) - x l * w k
    let a := fun i => weights x n d i / (x i - x l)
    have row (i) (hi : i ∈ range l) : weights x (n+1) w i = a i := by
      rw [weights]
      exact ite_eq_right (mem_range.mp hi).ne
    have last : weights x (n+1) w l = w 0 - ∑ i ∈ range l, a i := by
      rw [weights]
      exact ite_eq_left rfl
    induction m with
    | zero =>
      simp only [applyGrid,pow_zero,mul_one]
      rw [sum_range_succ,last]
      have e : (∑ i ∈ range l, weights x (n+1) w i) = ∑ i ∈ range l, a i :=
        sum_congr rfl row
      rw [e]
      ring
    | succ m prev =>
      have le : m ≤ n := Nat.le_of_succ_le_succ hm
      have step :
          applyGrid x (n+1) w (fun i => x i ^ (m+1)) -
            x l * applyGrid x (n+1) w (fun i => x i ^ m) =
            applyGrid x n d (fun i => x i ^ m) := by
        unfold applyGrid
        rw [mul_sum,← sum_sub_distrib,sum_range_succ]
        have vanish : weights x (n+1) w l * x l ^ (m+1) -
            x l * (weights x (n+1) w l * x l ^ m) = 0 := by ring
        rw [vanish,add_zero]
        apply sum_congr rfl
        intro i hi
        have ne : x i - x l ≠ 0 :=
          sub_ne_zero.mpr (fun e => (mem_range.mp hi).ne (inj e))
        have cancel : weights x (n+1) w i * (x i - x l) = weights x n d i := by
          rw [row i hi]
          exact div_mul_cancel₀ _ ne
        rw [← cancel]
        ring
      rw [prev (Nat.le_succ_of_le le),ih d le] at step
      unfold d at step
      linarith only [step]

theorem factor (x : ℕ → ℚ) (n : ℕ) (w f : ℕ → ℚ) (c : ℚ) :
    applyGrid x n w (fun i => c * f i) = c * applyGrid x n w f := by
  rw [applyGrid,applyGrid,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem distribute {A : Type} (x : ℕ → ℚ) (n : ℕ) (w : ℕ → ℚ)
    (s : Finset A) (f : A → ℕ → ℚ) :
    applyGrid x n w (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, applyGrid x n w (f a) := by
  simp only [applyGrid,mul_sum]
  rw [sum_comm]

end HasseJump.Clique.Slots.Grid
