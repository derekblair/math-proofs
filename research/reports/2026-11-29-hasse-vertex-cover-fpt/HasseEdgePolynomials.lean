import Mathlib

/-! Short integer coefficient lists in ascending powers of z = t - 5.
No division or degree bound is needed to check a row combination. -/
namespace HasseCounting.Stack.Pivot

abbrev Coeffs := List ℤ

def value (z : ℤ) : Coeffs → ℤ
  | [] => 0
  | a :: p => a + z * value z p

def plus : Coeffs → Coeffs → Coeffs
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

def times (p : Coeffs) : Coeffs → Coeffs
  | [] => []
  | b :: q => plus (p.map (b * ·)) (0 :: times p q)

theorem value_plus (z : ℤ) (p q : Coeffs) :
    value z (plus p q) = value z p + value z q := by
  induction p generalizing q with
  | nil => simp [plus, value]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, value]
    | cons b q => rw [plus, value, value, value, ih]; ring

private theorem value_scale (z b : ℤ) (p : Coeffs) :
    value z (p.map (b * ·)) = b * value z p := by
  induction p with
  | nil => simp [value]
  | cons a p ih => rw [List.map_cons, value, value, ih]; ring

theorem value_times (z : ℤ) (p q : Coeffs) :
    value z (times p q) = value z p * value z q := by
  induction q with
  | nil => simp [times, value]
  | cons b q ih =>
    rw [times, value_plus, value_scale, value, value, ih]
    ring

theorem value_zero (z : ℤ) (p : Coeffs) (h : p.all (fun a => decide (a = 0)) = true) :
    value z p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [value, h.1, ih h.2]

private theorem oriented (s z : ℤ) (hz : 0 ≤ z) (p : Coeffs)
    (h : p.all (fun a => decide (0 ≤ s*a)) = true) : value z p * s ≥ 0 := by
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [value, add_mul, mul_assoc, mul_comm a s]
    exact add_nonneg h.1 (mul_nonneg hz (ih h.2))

/-- Test three exceptional inputs directly, then use a strict constant
term and weak coefficient inequalities for the entire half-line. -/
def checkPhase (s : ℕ → ℤ) (p : Coeffs) : Bool :=
  decide (0 < s 2 * value (-3) p) && decide (0 < s 3 * value (-2) p) &&
  decide (0 < s 4 * value (-1) p) && decide (0 < s 5 * value 0 p) &&
  p.all (fun a => decide (0 ≤ s 5 * a))

theorem phase_pos (s : ℕ → ℤ) (p : Coeffs) (ok : checkPhase s p = true)
    (t : ℕ) (ht : 2 ≤ t) : 0 < s (min t 5) * value ((t : ℤ)-5) p := by
  simp only [checkPhase, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h₂,h₃⟩,h₄⟩,h₅⟩,rest⟩ := ok
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t by omega) with rfl | rfl | rfl | late
  · exact h₂
  · exact h₃
  · exact h₄
  rw [min_eq_right late]
  cases p with
  | nil => simp [value] at h₅
  | cons a p =>
    simp only [value, zero_mul, add_zero] at h₅
    rw [List.all_cons, Bool.and_eq_true] at rest
    have tail := oriented (s 5) ((t : ℤ)-5) (by omega) p rest.2
    rw [value, mul_add, mul_comm (s 5) (_ * _), mul_assoc]
    exact add_pos_of_pos_of_nonneg h₅ (mul_nonneg (by omega) tail)

end HasseCounting.Stack.Pivot
