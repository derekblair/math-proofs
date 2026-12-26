import Mathlib

namespace DecisionArithmetic

/-- A positive rational whose numerator exceeds its denominator cannot
    lie arbitrarily close to one at bounded denominator. -/
theorem numerator_gap (n d B : ℕ) (hd : 0 < d) (hnd : d < n) (hBd : d ≤ B) :
    (1:ℚ) + 1/(B:ℚ) ≤ (n:ℚ)/(d:ℚ) := by
  have hd' : 0 < (d:ℚ) := by exact_mod_cast hd
  have hB' : 0 < (B:ℚ) := by exact_mod_cast (hd.trans_le hBd)
  have hBd' : (d:ℚ) ≤ B := by exact_mod_cast hBd
  have hnd' : (d:ℚ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hnd)
  have hg : (1:ℚ)/(B:ℚ) ≤ 1/(d:ℚ) :=
    one_div_le_one_div_of_le hd' hBd'
  calc
    _ ≤ (1:ℚ) + 1/(d:ℚ) := by linarith only [hg]
    _ = ((d:ℚ)+1)/(d:ℚ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hnd' hd'.le

/-- A directed upward error strictly smaller than a separating gap
    preserves both the nonnegative and the negative certificate cases. -/
theorem upward_sign (h z gap eps : ℝ)
    (hg : 0 ≤ h ∨ h ≤ -gap) (hord : h ≤ z) (hd : z ≤ h+eps)
    (he : eps < gap) :
    z < 0 ↔ h < 0 := by
  constructor
  · intro hz; linarith
  · intro hh
    cases hg with
    | inl hp => linarith
    | inr hn => linarith

#print axioms numerator_gap
#print axioms upward_sign
end DecisionArithmetic
