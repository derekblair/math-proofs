import Mathlib

namespace PolynomialSpectrumArithmetic

theorem combine_levels (a b M q P R : ℕ)
    (hq : 1 ≤ q) (hR : R ≤ P)
    (hPrior : a^P ≤ M^(P-R)) (hNow : b^q ≤ M*a^(q-1)) :
    b^(q*P) ≤ M^(q*P-(q-1)*R) := by
  have hExp : P + (P-R)*(q-1) = q*P-(q-1)*R := by
    have h₁ : P-R + R = P := Nat.sub_add_cancel hR
    have h₂ : q-1 + 1 = q := Nat.sub_add_cancel hq
    have h₃ : (P-R)*(q-1) + R*(q-1) = P*(q-1) := by
      rw [← Nat.add_mul, h₁]
    have h₄ : P*(q-1) + P = P*q := by
      simpa only [Nat.mul_add, Nat.mul_one] using congrArg (fun z => P*z) h₂
    rw [Nat.mul_comm q P, Nat.mul_comm (q-1) R]
    omega
  calc
    b^(q*P) = (b^q)^P := by rw [pow_mul]
    _ ≤ (M*a^(q-1))^P := Nat.pow_le_pow_left hNow _
    _ = M^P * (a^P)^(q-1) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (q-1) P, pow_mul]
    _ ≤ M^P * (M^(P-R))^(q-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPrior _)
    _ = _ := by rw [← pow_mul, ← pow_add, hExp]

/-- An integer certificate for the exponent of a height chain of levels.
The level hypothesis is the integer form of convexity of each arity cost. -/
inductive LevelChain (M : ℕ) : ℕ → List ℕ → Prop
  | root : LevelChain M 1 []
  | step {a b q : ℕ} {qs : List ℕ} (prior : LevelChain M a qs)
      (hq : 1 ≤ q) (budget : b^q ≤ M*a^(q-1)) : LevelChain M b (q::qs)

theorem residual_le (qs : List ℕ) : (qs.map (· - 1)).prod ≤ qs.prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le q 1) ih

theorem exponent_certificate {M n : ℕ} {qs : List ℕ}
    (h : LevelChain M n qs) :
    n ^ qs.prod ≤ M ^ (qs.prod - (qs.map (· - 1)).prod) := by
  induction h with
  | root => simp
  | @step a b q qs prior hq hBudget ih =>
    simpa only [List.prod_cons, List.map_cons] using
      combine_levels a b M q qs.prod (qs.map (·-1)).prod
        hq (residual_le qs) ih hBudget

theorem two_levels (m n s : ℕ) (h₁ : s^2 ≤ m) (h₂ : n^2 ≤ m*s) :
    n^4 ≤ m^3 := by
  have h : LevelChain m n [2,2] :=
    LevelChain.step (LevelChain.step LevelChain.root (by decide) (by simpa using h₁))
      (by decide) (by simpa using h₂)
  simpa using exponent_certificate h

#print axioms combine_levels
#print axioms residual_le
#print axioms exponent_certificate
#print axioms two_levels
end PolynomialSpectrumArithmetic
