import Mathlib

namespace BNVCorrection

def P (x : ℕ) : ℕ := 4*x^4 + 4*x^3 + x^2 + 3*x

theorem difference (x : ℕ) :
    2 * P (x + 6) = P (x + 7) +
      (4*x^4 + 84*x^3 + 613*x^2 + 1713*x + 1158) := by
  unfold P
  ring

theorem initial (n : Fin 6) : P (n.val + 1) < 192 * 2^n.val := by
  fin_cases n <;> decide

theorem tail (x : ℕ) : P (x + 6) < 192 * 2^(x+5) := by
  induction x with
  | zero => decide
  | succ x ih =>
    have h := difference x
    have e : 192 * 2^(x+1+5) = 2 * (192 * 2^(x+5)) := by
      rw [show x+1+5 = (x+5)+1 by omega, pow_succ]
      ring
    change P (x+7) < 192 * 2^(x+1+5)
    omega

theorem all (n : ℕ) : P (n+1) < 192 * 2^n := by
  by_cases hn : n < 6
  · exact initial ⟨n, hn⟩
  · have h := tail (n-5)
    rwa [show n-5+5 = n by omega, show n-5+6 = n+1 by omega] at h

/-- The scalar estimate on an ordered list of positive dimensions once a
binary lower endpoint for each dimension has been provided. -/
theorem partition (L : List (ℕ × ℕ))
    (h : ∀ x ∈ L, 2^x.2 ≤ x.1) :
    (L.map fun x => P (x.2+1)).sum ≤ 192 * (L.map Prod.fst).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    have he := all x.2
    simp only [List.map_cons, List.sum_cons]
    omega

end BNVCorrection
