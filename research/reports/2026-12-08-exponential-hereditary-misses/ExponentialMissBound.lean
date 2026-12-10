import Mathlib

namespace ExponentialMissBound

-- Generic arithmetic once the written hereditary restriction and
-- bounded outside-miss score theorem supply the recurrence.
theorem pure_step (k r prev : ℕ)
    (h : k < 3*r) (hr : r ≤ prev) : k+1 ≤ 3*prev := by omega

theorem mixed_step (k r s prevR prevS : ℕ)
    (h : k+1 < 3*(r+s)) (hr : r ≤ prevR) (hs : s ≤ prevS) :
    k+2 ≤ 3*(prevR+prevS) := by omega

theorem unsigned_closed (G : ℕ → ℕ) (h0 : G 0 ≤ 1)
    (step : ∀ t, G (t+1)+2 ≤ 6*G t) :
    ∀ t, 5*G t ≤ 3*6^t+2 := by
  intro t
  induction t with
  | zero => simp; omega
  | succ t ih =>
    have h := step t
    rw [pow_succ]
    omega

-- Sum of signed caps S_t once all recurrence rows are in place.
theorem signed_sum_closed (S : ℕ → ℕ) (h2 : S 2 ≤ 8)
    (step : ∀ t, 2 ≤ t → S (t+1)+2*(t+1) ≤ 6*S t) :
    ∀ n, 25*S (n+2) ≤ 168*6^n+10*(n+2)+12 := by
  intro n
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have h := step (n+2) (by omega)
    have hn : n+1+2 = n+2+1 := by omega
    change 25*S (n+1+2) ≤ 168*6^(n+1)+10*(n+1+2)+12
    rw [hn, pow_succ]
    omega

theorem cap_arithmetic :
    3*2-1 = (5:ℕ) ∧ 3*(4+2)-2 = (16:ℕ) ∧
    2*5+2*16 = (42:ℕ) ∧ 3*5-1 = (14:ℕ) ∧
    3*(16+5)-2 = (61:ℕ) ∧ 3*(16+16)-2 = (94:ℕ) ∧
    2*14+2*61+94 = (244:ℕ) ∧ 6*244-10 = (1454:ℕ) := by decide

theorem near_width_general (D w t cap : ℕ)
    (ht : 1 ≤ t) (hcap : cap+t ≤ D) (hwidth : D ≤ w+t-1) :
    cap < w := by omega

#print axioms pure_step
#print axioms mixed_step
#print axioms unsigned_closed
#print axioms signed_sum_closed
#print axioms cap_arithmetic
#print axioms near_width_general
end ExponentialMissBound
