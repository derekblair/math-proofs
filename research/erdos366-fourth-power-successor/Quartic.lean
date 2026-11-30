import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Int.Defs
namespace Quartic366

theorem product (x : Int) : (x-1)*(x+1)*(x^2+1)=x^4-1 := by ring

theorem shared_plus_minus (x : Int) (p : Int) (h₁ : p ∣ x-1)
    (h₂ : p ∣ x+1) : p ∣ 2 := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  refine ⟨b-a, ?_⟩
  calc
    (2:Int) = (x+1)-(x-1) := by ring
    _ = p*(b-a) := by rw [ha,hb]; ring

theorem shared_minus_quadratic (x : Int) (p : Int) (h₁ : p ∣ x-1)
    (h₂ : p ∣ x^2+1) : p ∣ 2 := by
  have h : p ∣ (x-1)*(x+1) := dvd_mul_of_dvd_left h₁ _
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h₂
  refine ⟨b-a, ?_⟩
  calc
    (2:Int) = (x^2+1)-((x-1)*(x+1)) := by ring
    _ = p*(b-a) := by rw [ha,hb]; ring

theorem shared_plus_quadratic (x : Int) (p : Int) (h₁ : p ∣ x+1)
    (h₂ : p ∣ x^2+1) : p ∣ 2 := by
  have h : p ∣ (x+1)*(x-1) := dvd_mul_of_dvd_left h₁ _
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h₂
  refine ⟨b-a, ?_⟩
  calc
    (2:Int) = (x^2+1)-((x+1)*(x-1)) := by ring
    _ = p*(b-a) := by rw [ha,hb]; ring

theorem two_adic_odd (k : Int) :
    (2*k+1)^2+1 = 4*(k*k+k)+2 := by ring

theorem residual_patterns (a b : Nat)
    (h : 2*a+3*b ≤ 4) : b=0 ∨ (b=1 ∧ a=0) := by omega

#print axioms product
#print axioms shared_plus_minus
#print axioms shared_minus_quadratic
#print axioms shared_plus_quadratic
#print axioms two_adic_odd
#print axioms residual_patterns
end Quartic366
