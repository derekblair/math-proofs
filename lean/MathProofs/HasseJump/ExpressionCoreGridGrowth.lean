import MathProofs.HasseJump.ExpressionCoreGridCount

/-! # An explicit size threshold for trace overflow

This compares two functions of the number of names. The threshold
uses only an upper bound on the palette and the two search parameters.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param
open Profiles (width)

def cutoff (c e l : ℕ) := 2*(l+e+1) + (e+1).factorial*c*2^e

theorem choose_large {n c e l : ℕ} (big : cutoff c e l ≤ n) :
    c*(n+1)^e < (n-l).choose (e+1) := by
  let x := n-l+1-(e+1)
  unfold cutoff at big
  have high : (e+1).factorial*c*2^e < x := by dsimp [x]; omega
  have twice : n+1 ≤ 2*x := by dsimp [x]; omega
  have pos : 0 < x := Nat.zero_lt_of_lt high
  have cmp : (e+1).factorial * (c * (n+1)^e) < (e+1).factorial * (n-l).choose (e+1) := by
    calc
      _ ≤ (e+1).factorial * (c * (2*x)^e) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left twice _))
      _ = (e+1).factorial*c*2^e * x^e := by rw [mul_pow,← mul_assoc,← mul_assoc]
      _ < x * x^e := Nat.mul_lt_mul_of_pos_right high (Nat.pow_pos pos)
      _ = x^(e+1) := (pow_succ' x e).symm
      _ ≤ (n-l).descFactorial (e+1) := Nat.pow_sub_le_descFactorial _ _
      _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _
  exact lt_of_not_ge fun le => cmp.not_ge (Nat.mul_le_mul_left _ le)

def guideCap (k : ℕ) := Probe.budget true k
def threshold (k e l : ℕ) := cutoff (2^(guideCap k * guideCap k)) e l

theorem cap {p : Poset} {d : Bool} {k : ℕ} (le : width d p ≤ k) :
    (Probe.Table.improved d p).1 ≤ guideCap k := by
  have a := ((Probe.Table.improved_bounds d p).2.trans (min_le_left _ _)).trans
    (Probe.budget_le d p)
  have b : Probe.limit (width d p) ≤ Probe.limit k :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine a.trans ?_
  cases d <;> simp only [guideCap,Probe.budget,Bool.cond_true,Bool.cond_false] at b ⊢ <;> omega

theorem overflow {p : Poset} {d : Bool} {k e l : ℕ} (le : width d p ≤ k)
    (big : threshold k e l ≤ p.code.N) :
    allowance d e p < (p.code.N-l).choose (e+1) := by
  have c := cap le
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul c c))) (choose_large big)

end HasseJump.Clique.Search.Cores.Traces.Grid
