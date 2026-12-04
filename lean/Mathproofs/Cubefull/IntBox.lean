import Mathlib

namespace CubefullSearch
namespace IntBox

structure Row where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  b : ℤ
  deriving DecidableEq

def Row.zero : Row := ⟨0, 0, 0, 0, 0, 0, 0⟩

def Row.plus (r s : Row) : Row :=
  ⟨r.a0+s.a0, r.a1+s.a1, r.a2+s.a2, r.a3+s.a3, r.a4+s.a4, r.a5+s.a5, r.b+s.b⟩

def Row.scale (w : ℕ) (r : Row) : Row :=
  ⟨(w : ℤ)*r.a0, (w : ℤ)*r.a1, (w : ℤ)*r.a2, (w : ℤ)*r.a3, (w : ℤ)*r.a4, (w : ℤ)*r.a5, (w : ℤ)*r.b⟩

def Row.eval (r : Row) (x : Fin 6 → ℚ) : ℚ :=
  (r.a0 : ℚ)*x 0 + (r.a1 : ℚ)*x 1 + (r.a2 : ℚ)*x 2 +
  (r.a3 : ℚ)*x 3 + (r.a4 : ℚ)*x 4 + (r.a5 : ℚ)*x 5 + r.b

def Row.margin (r : Row) : ℤ :=
  min 0 r.a0 + min 0 r.a1 + min 0 r.a2 +
  min 0 r.a3 + min 0 r.a4 + min 0 r.a5 + r.b

def combine : List (ℕ × Row) → Row
  | [] => Row.zero
  | (w,r) :: tail => (r.scale w).plus (combine tail)

def check (cert : List (ℕ × Row)) : Bool :=
  decide (0 < (combine cert).margin)

theorem plus_eval (r s : Row) (x : Fin 6 → ℚ) :
    (r.plus s).eval x = r.eval x + s.eval x := by
  simp only [Row.plus, Row.eval, Int.cast_add]
  ring

theorem scale_eval (r : Row) (w : ℕ) (x : Fin 6 → ℚ) :
    (r.scale w).eval x = (w : ℚ) * r.eval x := by
  simp only [Row.scale, Row.eval, Int.cast_mul, Int.cast_natCast]
  ring

theorem combine_nonpos (cert : List (ℕ × Row)) (x : Fin 6 → ℚ)
    (h : ∀ p ∈ cert, p.2.eval x ≤ 0) : (combine cert).eval x ≤ 0 := by
  induction cert with
  | nil => simp [combine, Row.zero, Row.eval]
  | cons p tail ih =>
    rcases p with ⟨w,r⟩
    rw [combine, plus_eval, scale_eval]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) (h (w,r) (by simp)))
      (ih (fun p hp => h p (by simp [hp])))

theorem coordinate_lower (a : ℤ) (z : ℚ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    ((min 0 a : ℤ) : ℚ) ≤ (a : ℚ) * z := by
  by_cases h : 0 ≤ a
  · rw [min_eq_left h, Int.cast_zero]
    exact mul_nonneg (by exact_mod_cast h) h0
  · have h' : a ≤ 0 := le_of_not_ge h
    rw [min_eq_right h']
    calc
      (a : ℚ) = (a : ℚ) * 1 := (mul_one _).symm
      _ ≤ (a : ℚ) * z := mul_le_mul_of_nonpos_left h1 (by exact_mod_cast h')

theorem margin_lower (r : Row) (x : Fin 6 → ℚ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    (r.margin : ℚ) ≤ r.eval x := by
  have h0 := coordinate_lower r.a0 (x 0) (hx 0).1 (hx 0).2
  have h1 := coordinate_lower r.a1 (x 1) (hx 1).1 (hx 1).2
  have h2 := coordinate_lower r.a2 (x 2) (hx 2).1 (hx 2).2
  have h3 := coordinate_lower r.a3 (x 3) (hx 3).1 (hx 3).2
  have h4 := coordinate_lower r.a4 (x 4) (hx 4).1 (hx 4).2
  have h5 := coordinate_lower r.a5 (x 5) (hx 5).1 (hx 5).2
  simp only [Row.margin, Row.eval, Int.cast_add]
  linarith only [h0,h1,h2,h3,h4,h5]

/-- The test itself uses only natural and integer operations. -/
theorem sound (cert : List (ℕ × Row)) (ok : check cert = true) :
    ¬ ∃ x : Fin 6 → ℚ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (∀ p ∈ cert, p.2.eval x ≤ 0) := by
  rintro ⟨x,hx,hrows⟩
  have hpos : 0 < (combine cert).margin := of_decide_eq_true ok
  have hposq : 0 < ((combine cert).margin : ℚ) := by exact_mod_cast hpos
  exact (not_lt_of_ge (le_trans (margin_lower _ x hx) (combine_nonpos _ x hrows))) hposq

theorem all_sound (certs : List (List (ℕ × Row))) (ok : certs.all check = true) :
    ∀ cert ∈ certs,
      ¬ ∃ x : Fin 6 → ℚ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        (∀ p ∈ cert, p.2.eval x ≤ 0) := by
  intro cert h
  exact sound cert (List.all_eq_true.mp ok cert h)

end IntBox
end CubefullSearch

#print axioms CubefullSearch.IntBox.sound
#print axioms CubefullSearch.IntBox.all_sound
