import MathProofs.HasseJump.SignedIntervalProbeCost
import MathProofs.HasseJump.SignedIntervalPacket
import MathProofs.HasseJump.CountTemplateWidth

/-! # Paying for just the first successful presentation

Both probes fit the smaller actual treewidth allowance. The graph
chosen by the probes has width at most five times that smaller width
plus five. A fixed power of the same allowance therefore pays for
compiling the chosen graph.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Frontier.Transfer.Traversal (trialBudget)
open Targets (Source)

def allowance (k : ℕ) := (k+2)^(73*(k+1))

theorem allowance_mono : Monotone allowance := by
  intro a b h
  unfold allowance
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)))

theorem trial_le (k : ℕ) : trialBudget k ≤ allowance k := by
  have base : 3 ≤ (k+2)^2 :=
    (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  refine (Nat.pow_le_pow_left base (4*(k+1)+1)).trans ?_
  rw [← pow_mul,allowance]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

theorem index_le (k : ℕ) : k ≤ allowance k :=
  (show k < 2^k from Nat.lt_two_pow_self).le.trans
    ((Nat.pow_le_pow_left (show 2 ≤ k+2 by omega) k).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : k ≤ 73*(k+1))))

theorem probe_le (x : Source) :
    probeCost x ≤ allowance (width x) + allowance (width x) + csize x := by
  have h := allowance_mono (first_le x)
  exact Nat.add_le_add_right (Nat.add_le_add ((trial_le _).trans h) ((index_le _).trans h)) _

theorem chosen_width (x : Source) :
    treewidth (HasseAdj (chosen x).1.code.rel) ≤ 5*(width x + 1) := by
  have e : (chosen x).1 = (bif originalFirst x then x.1 else thin x) := by
    unfold chosen
    cases originalFirst x <;> rfl
  rw [e]
  exact chosen_le x

theorem factor_le (x : Source) : Guarded.factor (chosen x).1 ≤ allowance (width x)^24 := by
  let k := width x
  have h := allowance_mono (chosen_width x)
  refine h.trans ?_
  have base : 5*(k+1)+2 ≤ (k+2)^4 := by
    have m := Nat.pow_le_pow_left (show 2 ≤ k+2 by omega) 3
    have t := Nat.mul_le_mul_right (k+2) m
    rw [pow_succ]
    omega
  refine (Nat.pow_le_pow_left base (73*(5*(k+1)+1))).trans ?_
  change ((k+2)^4)^(73*(5*(k+1)+1)) ≤ ((k+2)^(73*(k+1)))^24
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

end HasseJump.Clique.Active.Interval
