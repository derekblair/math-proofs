import MathProofs.HasseJump.ExpressionSaturateCycle
import MathProofs.HasseJump.ExpressionSaturateWriter

/-! # Even the reduced directory cannot always be written in FPT time

This is an obstruction for the explicit list of colourings. The output
of expression discovery is a single tape and has no such lower bound here.
-/

namespace HasseJump.Clique.Search.Saturated.Pentagon
open HasseTreedepth Param
open Frontier.Exact.Power (factor absorb)
open Local (peak work Writer directory)

variable (d : Bool)

theorem expensive (n : ℕ) : 4^(n+5) ≤ peak d (tail n) := by
  obtain ⟨i,hi,e⟩ := whole n
  have le := Local.work_bound d (tail n) hi
  rw [e,Local.work_eq,unresolved,Bool.cond_false,size] at le
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ (Two.lower 4 0 d _ le_rfl (large n))) _).trans le

theorem long (n : ℕ) : 4^(n+5) ≤ (directory d (tail n)).length :=
  (expensive d n).trans (Local.peak_length d _)

theorem obstruction : ¬ Writer treeModel d (fun p => ∃ n, p = tail n) := by
  intro h
  obtain ⟨g,e,bound⟩ := Local.peak_of_writer h
  let C := Param.sup g 5
  let n := 5^((factor C e + e)*2)+1
  have small : 3^n ≤ C * (5+n+1)^e := by
    have lower : 3^n ≤ 4^(n+5) := (Nat.pow_le_pow_left (by decide : 3 ≤ 4) n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    have upper := (bound (tail n) ⟨n,rfl⟩).trans
      (Nat.mul_le_mul_right _ (Param.le_sup g (bounded n d)))
    rw [Nat.add_comm 5 n]
    exact lower.trans ((expensive d n).trans upper)
  have bad := (show n < 3^n from lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)).le.trans (absorb (by decide : 2 ≤ 5) small)
  exact Nat.not_succ_le_self _ bad

theorem no_writer : ¬ Writer treeModel d (fun _ => True) := by
  rintro ⟨t,run,g,e,h⟩
  exact obstruction d ⟨t,run,g,e,fun p _ => h p trivial⟩

end HasseJump.Clique.Search.Saturated.Pentagon
