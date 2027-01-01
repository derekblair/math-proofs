import MathProofs.HasseJump.BagLeafManySlots
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-! # Cubic charges per incident edge

Apply the exact generation bounds separately before taking the
product. The exponent depends on the sum of the cubes, so a single
large adhesion does not inflate the charges of the small ones.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Interior Interior.Edit

variable {n : ℕ} {c : Config n}

theorem budget_quad (S : Area n) : budget S ≤ 5*(S.card+1)^2 := by
  have a : S.card + 1 ≤ (S.card+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold budget
  calc
    _ ≤ (S.card+1)*(4*(S.card+1)) + (S.card+1)^2 :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ = _ := by ring

theorem budget_exp (S : Area n) : 1 + budget S ≤ 2^(3+2*S.card) := by
  have h := budget_quad S
  have pos : 0 < (S.card+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  calc
    _ ≤ 8*(S.card+1)^2 := by omega
    _ ≤ 2^3*(2^S.card)^2 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self _)
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mul_comm S.card]

theorem words_exp (a : ℕ) : wordsLimit a ≤ 2^(6*(a+1)) := by
  have h : 2*a+2 ≤ 2^(2*a+2) := (show 2*a+2 < 2^(2*a+2) from Nat.lt_two_pow_self).le
  unfold wordsLimit
  refine (Nat.mul_le_mul_right _ h).trans_eq ?_
  rw [← pow_add,← pow_add]
  congr 1
  omega

theorem base_exp (S : Area n) : Interior.Edit.base S S.card ≤ 2^(10*(S.card+1)) := by
  let k := 6*(S.card+1)+(3+2*S.card)
  have h : wordsLimit S.card * (1 + budget S) ≤ 2^k := by
    unfold k
    rw [pow_add]
    exact Nat.mul_le_mul (words_exp _) (budget_exp _)
  have l : 2*(S.card+1) + (S.card + S.card) ≤ 2^k := by
    have sm : 2*(S.card+1) + (S.card + S.card) ≤ k := by unfold k; omega
    exact sm.trans (show k < 2^k from Nat.lt_two_pow_self).le
  unfold Interior.Edit.base
  refine (Nat.add_le_add l h).trans ?_
  rw [← two_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)

def cube (S : Area n) := (S.card+1)^3

theorem scripts_exp (S : Area n) :
    Interior.Edit.base S S.card ^ budget S ≤ 2^(50*cube S) := by
  refine (Nat.pow_le_pow_left (base_exp S) _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ (budget_quad S)).trans_eq ?_
  unfold cube
  ring

theorem slots_exp (S : Area n) :
    budget S * (8*S.card+8) + 1 ≤ 2^(40*cube S) := by
  have h : budget S * (8*S.card+8) ≤ 40*cube S := by
    refine (Nat.mul_le_mul_right _ (budget_quad S)).trans_eq ?_
    unfold cube
    ring
  exact (Nat.succ_le_succ h).trans Nat.lt_two_pow_self

theorem choices_exp (cheap : Cheap c c.outgoing.card) :
    (choices c).length ≤ 2^(90*cube c.outgoing) := by
  refine (choices_bound cheap).trans ((Nat.mul_le_mul (scripts_exp _) (slots_exp _)).trans_eq ?_)
  rw [← pow_add,← Nat.add_mul]

/-- Count choices before any tests or deduplication. The local pair
is the bag and seen set. The output has no incoming slot. -/
theorem directory_bound {ι : Type} [Fintype ι] (U : Area n) (inputs : ι → Config n)
    (out : Config n) (cheap : ∀ i, Cheap (inputs i) (inputs i).outgoing.card)
    (price : Cheap out out.outgoing.card) :
    (masks U).length * (masks U).length * (heads out).length *
        (∏ i, (choices (inputs i)).length) ≤
      2^(90*(U.card + cube out.outgoing + ∑ i, cube (inputs i).outgoing)) := by
  have bound : (∏ i, (choices (inputs i)).length) ≤
      ∏ i, 2^(90*cube (inputs i).outgoing) :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => choices_exp (cheap i))
  have hd := (heads_bound price).trans (scripts_exp _)
  rw [prod_pow_eq_pow_sum,← mul_sum] at bound
  rw [masks_length]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) bound).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end HasseJump.Frontier.Detour.Leaf.Port.Many
