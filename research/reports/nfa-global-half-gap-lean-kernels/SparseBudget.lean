import Mathlib

namespace NfaSparseBudget

/-- Uniform fixed-window density, using only exact integer inequalities. -/
theorem two_times_trimmed_mul {n B d : ℕ} (hB : 0<B) (hs : 2*d*B≤n) :
    n ≤ (2*B)*(n/B+1-d) := by
  have hq : 2*d ≤ n/B := (Nat.le_div_iff_mul_le hB).2 hs
  have hn : n < B*(n/B+1) := by
    have h1 := Nat.mod_lt n hB
    have h2 := Nat.div_add_mod n B
    calc
      n = B*(n/B)+(n%B) := h2.symm
      _ < B*(n/B)+B := Nat.add_lt_add_left h1 _
      _ = B*(n/B+1) := by ring
  have hq' : n/B+1 ≤ 2*(n/B+1-d) := by omega
  calc
    n ≤ B*(n/B+1) := hn.le
    _ ≤ B*(2*(n/B+1-d)) := Nat.mul_le_mul_left B hq'
    _ = _ := by ring

/-- A fixed uniform strict score bound guarantees the power-form
bad-subset avoidance inequality after retaining a density-1/B class. -/
theorem sparse_implies_avoidance_budget {n B d C F : ℕ}
    (hB : 0<B) (hs : 2*d*B≤n) (hf : F*C*(2*B)^d < n^d) :
    F*C < (n/B+1-d)^d := by
  have hp := Nat.pow_le_pow_left (two_times_trimmed_mul hB hs) d
  rw [mul_pow] at hp
  exact Nat.lt_of_mul_lt_mul_right (hf.trans_le (by simpa [mul_comm] using hp))

/-- Integer dichotomy useful for the contrapositive top-degree lower
bound: when the local avoidance bound fails, f is at least n^d divided
by its fixed multiplier in rational form. -/
theorem not_small_lower_bound {n d C B F : ℕ} (hC : 0<C) (hB : 0<B)
    (hn : ¬ F*C*(2*B)^d < n^d) :
    (n:ℚ)^d / ((C:ℚ)*(2*(B:ℚ))^d) ≤ (F:ℚ) := by
  have hden : (0:ℚ) < (C:ℚ)*(2*(B:ℚ))^d := by positivity
  apply (div_le_iff₀ hden).2
  have hle := Nat.le_of_not_gt hn
  exact_mod_cast (show n^d ≤ F*(C*(2*B)^d) by simpa [Nat.mul_assoc] using hle)

#print axioms two_times_trimmed_mul
#print axioms sparse_implies_avoidance_budget
#print axioms not_small_lower_bound
end NfaSparseBudget
