import Mathlib

namespace VertexIntegrityJumpMoments

open Finset
open scoped Polynomial

variable {L E R : Type*} [DecidableEq E] [CommRing R]

/-- The generating polynomial of marked arc sets can be summed either
over extensions first or over the fixed universe of prescribed arcs. -/
theorem jump_moments (extensions : Finset L) (U : Finset E)
    (B : L → Finset E) (hU : ∀ l ∈ extensions, B l ⊆ U) (u : R) :
    (∑ l ∈ extensions, (1+u)^(B l).card) =
      ∑ S ∈ U.powerset, u^S.card *
        ((extensions.filter fun l => S ⊆ B l).card : R) := by
  classical
  calc
    _ = ∑ l ∈ extensions, ∑ S ∈ (B l).powerset, u^S.card := by
      apply sum_congr rfl
      intro l _
      simpa [add_comm (1:R) u] using (sum_pow_mul_eq_add_pow u (1:R) (B l)).symm
    _ = ∑ l ∈ extensions, ∑ S ∈ U.powerset, if S ⊆ B l then u^S.card else 0 := by
      apply sum_congr rfl
      intro l hl
      rw [← sum_filter]
      congr 1
      ext S
      simp only [mem_filter,mem_powerset]
      exact ⟨fun h => ⟨h.trans (hU l hl),h⟩, And.right⟩
    _ = ∑ S ∈ U.powerset, ∑ l ∈ extensions, if S ⊆ B l then u^S.card else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro S _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

#print axioms jump_moments

theorem jump_moment_coefficient (extensions : Finset L) (U : Finset E)
    (B : L → Finset E) (hU : ∀ l ∈ extensions, B l ⊆ U) (k : ℕ) :
    (∑ l ∈ extensions, (1 + (Polynomial.X : ℤ[X]))^(B l).card).coeff k =
      ∑ S ∈ U.powerset with S.card = k,
        ((extensions.filter fun l => S ⊆ B l).card : ℤ) := by
  classical
  rw [jump_moments extensions U B hU, Polynomial.finsetSum_coeff, sum_filter]
  apply sum_congr rfl
  intro S _
  rw [show (Polynomial.X : ℤ[X])^S.card *
      (↑((extensions.filter fun l => S ⊆ B l).card) : ℤ[X]) =
      Polynomial.monomial S.card ((extensions.filter fun l => S ⊆ B l).card : ℤ) by
    rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.C_mul_X_pow_eq_monomial]]
  rw [Polynomial.coeff_monomial]

#print axioms jump_moment_coefficient
end VertexIntegrityJumpMoments
