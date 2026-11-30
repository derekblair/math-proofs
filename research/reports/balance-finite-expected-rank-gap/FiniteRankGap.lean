import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace FiniteRankGap

theorem midpoint (d u w : ℚ) :
    4*(d+w)*(u+w) ≤ (d+u+2*w)^2 ∧
      ((d+u+2*w)^2 = 4*(d+w)*(u+w) ↔ d=u) := by
  have hx : (d+u+2*w)^2 - 4*(d+w)*(u+w) = (d-u)^2 := by ring
  have hsq : 0 ≤ (d-u)^2 := sq_nonneg _
  constructor
  · linarith
  · constructor
    · intro e
      have he : (d-u)^2 = 0 := by linarith
      have hz : d-u=0 := by
        have hzz : (d-u)*(d-u)=0 := by simpa only [pow_two] using he
        exact (mul_eq_zero.mp hzz).elim id id
      linarith
    · intro e
      rw [e]
      ring

theorem strict_width_substitution {d a w : ℚ} (hd : 0 < d) (ha : a < w) :
    d*(a-1)*(d+w) < d*(w-1)*(d+a) := by
  have hs : 0 < d*(w-a)*(d+1) :=
    mul_pos (mul_pos hd (sub_pos.mpr ha)) (by linarith)
  have hi : d*(w-1)*(d+a)-d*(a-1)*(d+w) = d*(w-a)*(d+1) := by ring
  linarith

theorem bound_normal_form (n w : ℚ) (h : n+2*w ≠ 0) :
    2*w-1 - 4*w*(w-1)/(n+2*w) = 1+2*n*(w-1)/(n+2*w) := by
  field_simp
  ring

theorem boundary_formula (m w : ℚ) (h : m+1 ≠ 0) (hw : w ≠ 0) :
    2*(w-(w-1)/(m+1))-1
      = 1+2*(2*w*m)*(w-1)/(2*w*m+2*w) := by
  have hx : 2*w*m+2*w = 2*w*(m+1) := by ring
  rw [hx]
  have h2 : 2*w*(m+1) ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hw) h
  field_simp
  ring

#print axioms midpoint
#print axioms strict_width_substitution
#print axioms bound_normal_form
#print axioms boundary_formula
end FiniteRankGap
