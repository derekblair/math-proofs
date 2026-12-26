import Mathlib

open scoped MvPolynomial
open MvPowerSeries

namespace SmallBoxFrobenius

/-- Within the small box, Frobenius expansion contributes only its constant term. -/
theorem coeff_mul_expand {σ R : Type*} [CommRing R]
    (p : ℕ) (hp : p ≠ 0) (F Q : MvPowerSeries σ R) (b : σ →₀ ℕ)
    (small : ∀ i, b i < p) :
    coeff b (F * Q.expand p hp) = coeff b F * constantCoeff Q := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (b, 0)]
  · rw [coeff_zero_eq_constantCoeff, constantCoeff_expand]
  · intro v hmem hne
    have eq : v.1 + v.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
    have nz : v.2 ≠ 0 := by
      intro hv
      have hv' : v.1 = b := by simpa [hv] using eq
      exact hne (Prod.ext hv' hv)
    obtain ⟨i, hi⟩ : ∃ i, v.2 i ≠ 0 := by
      by_contra! hb
      exact nz (Finsupp.ext fun i ↦ by simpa using hb i)
    have he := congrArg (fun a : σ →₀ ℕ ↦ a i) eq
    have vle : v.2 i ≤ b i := by
      simp only [Finsupp.add_apply] at he
      omega
    have hnd : ¬ p ∣ v.2 i := fun h ↦
      (not_le_of_gt (lt_of_le_of_lt vle (small i))) (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h)
    rw [coeff_expand_of_not_dvd p hp Q hnd, mul_zero]
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero b))).elim

/-- The rational series F with FQ=P agrees in the small box with P·Q^(p−1).
Here P and Q are polynomials, and the equation FQ=P is in formal series. -/
theorem rational_small_box {σ : Type*} {p : ℕ} [hp : Fact p.Prime]
    (F : MvPowerSeries σ (ZMod p)) (P Q : MvPolynomial σ (ZMod p))
    (b : σ →₀ ℕ) (unit : Q.coeff 0 = 1)
    (eq : F * (Q : MvPowerSeries σ (ZMod p)) = (P : MvPowerSeries σ (ZMod p)))
    (small : ∀ i, b i < p) :
    coeff b F = (P * Q^(p-1)).coeff b := by
  have p0 := hp.out.ne_zero
  have h := coeff_mul_expand p p0 F (Q : MvPowerSeries σ (ZMod p)) b small
  have hconst : constantCoeff (Q : MvPowerSeries σ (ZMod p)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe, unit]
  rw [hconst, mul_one] at h
  rw [expand_eq_expand, MvPolynomial.expand_zmod, MvPolynomial.coe_pow] at h
  have hp' : p = (p-1)+1 := by have := hp.out.one_le; omega
  calc
    coeff b F = coeff b (F * (Q : MvPowerSeries σ (ZMod p))^p) := h.symm
    _ = coeff b ((P : MvPowerSeries σ (ZMod p)) *
          (Q : MvPowerSeries σ (ZMod p))^(p-1)) := by
      conv_lhs => rw [show (Q : MvPowerSeries σ (ZMod p))^p =
        (Q : MvPowerSeries σ (ZMod p))^((p-1)+1) from congrArg _ hp']
      rw [pow_succ', ← mul_assoc, eq]
    _ = (P * Q^(p-1)).coeff b := by
      rw [← MvPolynomial.coe_pow, ← MvPolynomial.coe_mul, MvPolynomial.coeff_coe]

#print axioms coeff_mul_expand
#print axioms rational_small_box
end SmallBoxFrobenius
