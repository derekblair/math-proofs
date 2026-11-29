import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
open Finset
namespace LocalObstruction
theorem product_lower {α : Type*} (S : Finset α) (f : α → ℚ)
    (nn : ∀ s ∈ S, 0 ≤ f s) (hi : ∀ s ∈ S, f s ≤ 1) :
    1-(∑ s ∈ S, f s) ≤ ∏ s ∈ S, (1-f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have nna : 0 ≤ f a := nn _ (mem_insert_self _ _)
    have hia : f a ≤ 1 := hi _ (mem_insert_self _ _)
    have ns : (0:ℚ) ≤ ∑ s ∈ S, f s :=
      Finset.sum_nonneg (fun s hs => nn _ (mem_insert_of_mem hs))
    have it := ih (fun s hs => nn _ (mem_insert_of_mem hs))
       (fun s hs => hi _ (mem_insert_of_mem hs))
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-f a)*(1-∑ s ∈ S, f s) := by nlinarith [mul_nonneg nna ns]
      _ ≤ _ := mul_le_mul_of_nonneg_left it (sub_nonneg.mpr hia)
#print axioms product_lower
end LocalObstruction
