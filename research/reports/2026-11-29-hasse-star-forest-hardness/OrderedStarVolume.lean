import Mathlib

namespace OrderedStarVolume
open MeasureTheory intervalIntegral

/-- Integrating one item root after its free private predecessors have
been integrated gives the exact endpoint binomial factor. -/
theorem one_star (a b : ℝ) (d : ℕ) (hd : 0 < d) :
    (∫ x in a..b, x^(d-1)) = (b^d-a^d)/(d : ℝ) := by
  have he : d-1+1=d := by omega
  rw [integral_pow]
  have hr : ((d-1 : ℕ) : ℝ)+1 = (d : ℝ) := by exact_mod_cast he
  rw [he,hr]

/-- Inner-to-outer prefix integration, with the outermost exponent
listed first in this inductive presentation. -/
noncomputable def monomialIntegral : List ℕ → ℝ → ℝ
  | [], _ => 1
  | a::rest, y => ∫ x in (0 : ℝ)..y, monomialIntegral rest x * x^a

noncomputable def coefficient : List ℕ → ℝ
  | [] => 1
  | a::rest => coefficient rest / ((a+rest.sum+rest.length+1 : ℕ) : ℝ)

theorem exact_prefix_integral (a : List ℕ) (y : ℝ) :
    monomialIntegral a y = coefficient a * y^(a.sum+a.length) := by
  induction a generalizing y with
  | nil => simp [monomialIntegral,coefficient]
  | cons a rest ih =>
    simp only [monomialIntegral, ih, mul_assoc, ← pow_add]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero]
    simp only [coefficient, List.sum_cons, List.length_cons]
    have hn : rest.sum+rest.length+a+1=a+rest.sum+(rest.length+1) := by omega
    have hd : rest.sum+rest.length+a+1=a+rest.sum+rest.length+1 := by omega
    have hc : ((rest.sum+rest.length+a : ℕ) : ℝ)+1 =
        ((a+rest.sum+rest.length+1 : ℕ) : ℝ) := by exact_mod_cast hd
    rw [hc,hn]
    ring

#print axioms one_star
#print axioms exact_prefix_integral
end OrderedStarVolume
