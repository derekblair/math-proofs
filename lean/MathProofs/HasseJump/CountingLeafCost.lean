import MathProofs.HasseJump.CountingLeaf

/-! # Separating the machine and full-code conventions

This concerns one prescribed concatenation. It gives no lower bound
for using a different reduction or solving the source directly.
-/

namespace HasseJump.WeightedCNF.Leaf
open HasseTreedepth Param

theorem code (n : ℕ) : csize (second n) = 2^n+3 := rfl

theorem long (c d : ℕ) : ∃ n : ℕ, c*(n+1)^d < 2^n := by
  let k := c*(d+1)^d
  let n := (d+1)*k
  have small : n+1 ≤ (d+1)*2^k := by
    have h : k+1 ≤ 2^k := Nat.lt_two_pow_self
    refine le_trans ?_ (Nat.mul_le_mul_left (d+1) h)
    rw [Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.succ_pos d) _
  refine ⟨n,(Nat.mul_le_mul_left c (Nat.pow_le_pow_left small d)).trans_lt ?_⟩
  rw [mul_pow,← Nat.mul_assoc]
  have exp : 2^n = 2^k * (2^k)^d := by
    rw [show n = k + k*d by unfold n; ring,pow_add,pow_mul (2 : ℕ) k d]
  rw [exp]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)

theorem unwritten (M : CostModel) : ¬ WordTable M source binary second := by
  intro r
  obtain ⟨f,d,h⟩ := r.2.1
  obtain ⟨n,large⟩ := long (f 0) d
  have le : csize (second n) ≤ f 0 * (n+1)^d := h n
  rw [code] at le
  omega

theorem separation (M : CostModel) :
    CallTable M source binary second ∧ FPT M binary ∧ ¬ WordTable M source binary second := by
  have eq : (fun n => CallTable.expand (replace M) (first n)) = second := by
    funext n
    change [second n].flatten = second n
    rw [List.flatten_cons,List.flatten_nil,List.append_nil]
  have calls := (start M).calls.substitute (replace M)
  rw [eq] at calls
  exact ⟨calls,solved M,unwritten M⟩

end HasseJump.WeightedCNF.Leaf
