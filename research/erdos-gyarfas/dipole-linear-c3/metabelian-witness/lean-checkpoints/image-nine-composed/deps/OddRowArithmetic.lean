import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-! Certificate algebra for 2-saturated integer row memberships in odd fibers. -/
namespace MetabelianOddRows

variable {R M : Type*} [AddCommGroup R] [AddCommGroup M]

theorem two_zero_of_odd (odd : Nat.card M % 2 = 1) {x : M} (h : x+x = 0) :
    x = 0 := by
  have h2 : addOrderOf x ∣ 2 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa only [two_nsmul] using h)
  have hc : addOrderOf x ∣ Nat.card M := addOrderOf_dvd_natCard x
  have hg : Nat.gcd 2 (Nat.card M) = 1 := by
    rw [Nat.gcd_rec, odd]
    simp
  have hd := Nat.dvd_gcd h2 hc
  rw [hg] at hd
  simpa only [one_nsmul] using (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd)

theorem two_pow_zero_of_odd (odd : Nat.card M % 2 = 1) (n : Nat) {x : M}
    (h : 2^n • x = 0) : x = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    apply two_zero_of_odd odd
    rw [Nat.pow_succ, Nat.mul_comm _ 2, mul_nsmul, two_nsmul, nsmul_add] at h
    exact h

def combine : List (ℤ × R) → R
  | [] => 0
  | (c,r)::terms => c • r + combine terms

theorem combine_maps_to_zero (eval : R →+ M) (terms : List (ℤ × R))
    (h : ∀ cr ∈ terms, eval cr.2 = 0) : eval (combine terms) = 0 := by
  induction terms with
  | nil => exact map_zero eval
  | cons cr terms ih =>
    obtain ⟨c,r⟩ := cr
    have hr : eval r = 0 := h (c,r) (by simp)
    change eval (c • r + combine terms) = 0
    rw [map_add, map_zsmul, hr, smul_zero]
    rw [ih (fun cr hc => h cr (by simp [hc])), add_zero]

/-- An exact integer identity (2^n r=Σ_i c_i r_i) is a sound, compact
certificate that r vanishes in every concrete odd abelian fiber. -/
theorem check_dyadic_integer_certificate (eval : R →+ M) (odd : Nat.card M % 2 = 1)
    (n : Nat) (target : R) (terms : List (ℤ × R))
    (valid : 2^n • target = combine terms) (h : ∀ cr ∈ terms, eval cr.2 = 0) :
    eval target = 0 := by
  apply two_pow_zero_of_odd odd n
  rw [← map_nsmul, valid]
  exact combine_maps_to_zero eval terms h

#print axioms two_zero_of_odd
#print axioms check_dyadic_integer_certificate

end MetabelianOddRows
