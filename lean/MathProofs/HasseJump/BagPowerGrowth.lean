import MathProofs.HasseJump.BagPowerRange

/-! # Absorbing the vertex polynomial in the ternary table bound

Split n into blocks longer than twice the degree. After squaring the
bound, all the complete blocks together cost at most one copy of 3^n.
-/

namespace HasseJump.Frontier.Exact.Power
open HasseTreedepth Param

private theorem blocks (n e : ℕ) :
    ∃ q, n+1 ≤ (2*e+1)*3^q ∧ q*e*2 ≤ n := by
  let d := 2*e+1
  let q := n/d
  have parts : n%d + d*q = n := Nat.mod_add_div n d
  have small := Nat.mod_lt n (show 0 < d from Nat.succ_pos _)
  have pow : q+1 ≤ 3^q :=
    (show q+1 ≤ 2^q from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  refine ⟨q,le_trans ?_ (Nat.mul_le_mul_left d pow),?_⟩
  · rw [Nat.mul_succ]
    omega
  · have eq : d*q = q*e*2 + q := by unfold d; ring
    exact ((Nat.le_add_right _ q).trans_eq eq.symm).trans
      ((Nat.le_add_left (d*q) (n%d)).trans_eq parts)

private theorem cancel_square {n a e q : ℕ} (h : 3^n ≤ a*(3^q)^e)
    (small : q*e*2 ≤ n) : 3^n ≤ a^2 := by
  have square := Nat.pow_le_pow_left h 2
  rw [mul_pow,← pow_mul (3 : ℕ) q e,← pow_mul (3 : ℕ) (q*e) 2] at square
  have cap : 3^(q*e*2) ≤ 3^n := Nat.pow_le_pow_right (by decide) small
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 3^n by positivity)
  rw [← pow_two (3^n), Nat.mul_comm (3^n) (a^2)]
  exact square.trans (Nat.mul_le_mul_left _ cap)

def factor (c e : ℕ) := c*(2*(2*e+1))^e

theorem absorb {n b c e : ℕ} (base : 2 ≤ b) (h : 3^n ≤ c*(b+n+1)^e) :
    3^n ≤ b^((factor c e + e)*2) := by
  obtain ⟨q,le,small⟩ := blocks n e
  have step : b+n+1 ≤ 2*b*((2*e+1)*3^q) :=
    le_trans (show b+n+1 ≤ 2*b*(n+1) by nlinarith) (Nat.mul_le_mul_left _ le)
  have upper : 3^n ≤ (factor c e * b^e)*(3^q)^e := by
    refine h.trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left step e)).trans_eq ?_)
    simp only [factor,mul_pow]
    ring
  have constant : factor c e ≤ b^(factor c e) :=
    (show factor c e < 2^(factor c e) from Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left base _)
  rw [pow_mul,pow_add]
  exact (cancel_square upper small).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ constant) 2)

noncomputable def base (P : Poset) :=
  let w := treewidth (HasseAdj P.code.rel)
  (w+2)^(w+1)

theorem base_ge (P : Poset) : 2 ≤ base P := by
  let w := treewidth (HasseAdj P.code.rel)
  have h : (w+2)^1 ≤ (w+2)^(w+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at h
  exact (show 2 ≤ w+2 by omega).trans h

theorem region_iff_base (d : ℕ) (P : Poset) :
    region d P ↔ 3^P.code.N ≤ base P ^ d := by
  dsimp only [region,base]
  rw [← pow_mul,Nat.mul_comm d]

end HasseJump.Frontier.Exact.Power
