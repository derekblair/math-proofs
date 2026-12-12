import Mathlib
import Mathlib.Algebra.Polynomial.RuleOfSigns

namespace GeneralizedVandermonde
open Polynomial

theorem variation_add_one_le_support (p : ℚ[X]) (hp : p ≠ 0) :
    p.signVariations + 1 ≤ p.support.card := by
  by_cases h : p.eraseLead = 0
  · have hp' : p = monomial p.natDegree p.leadingCoeff := by
      simpa [h] using p.eraseLead_add_monomial_natDegree_leadingCoeff.symm
    have hc := card_support_eq_one_of_eraseLead_eq_zero hp h
    rw [hc, hp', signVariations_monomial]
  · have he := variation_add_one_le_support p.eraseLead h
    have hc := card_support_eraseLead_add_one hp
    have hs := signVariations_le_eraseLead_succ p
    omega
termination_by p.support.card
decreasing_by exact eraseLead_support_card_lt hp

/-- Positive nodes annihilate a sparse polynomial only when there are
strictly fewer nodes than nonzero monomials. -/
theorem positive_nodes_lt_support (p : ℚ[X]) (hp : p ≠ 0) (s : Finset ℚ)
    (pos : ∀ x ∈ s, 0 < x) (zero : ∀ x ∈ s, p.eval x = 0) :
    s.card < p.support.card := by
  have hs : s ⊆ (p.roots.filter (fun x => 0 < x)).toFinset := by
    intro x h
    rw [Multiset.mem_toFinset, Multiset.mem_filter, Polynomial.mem_roots hp]
    exact ⟨zero x h, pos x h⟩
  have h₁ := Finset.card_le_card hs
  have h₂ := Multiset.toFinset_card_le (p.roots.filter (fun x => 0 < x))
  have h₃ := roots_countP_pos_le_signVariations p
  rw [Multiset.countP_eq_card_filter] at h₃
  have h₄ := variation_add_one_le_support p hp
  omega

theorem positive_generalized_vandermonde {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℚ) (e : ι → ℕ) (hx : Function.Injective x)
    (he : Function.Injective e) (pos : ∀ i, 0 < x i) :
    (Matrix.of (fun i j => x i ^ e j)).det ≠ 0 := by
  let M : Matrix ι ι ℚ := Matrix.of fun i j => x i ^ e j
  have ker (u : ι → ℚ) (hu : M.mulVec u = 0) : u = 0 := by
    let P : ℚ[X] := ∑ j, monomial (e j) (u j)
    have coeff_at (j : ι) : P.coeff (e j) = u j := by
      simp only [P, finsetSum_coeff, coeff_monomial]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have ne : e j ≠ e i := fun h => hij (he h.symm)
        simp [Ne.symm ne]
      · simp
    have hle : P.support.card ≤ Fintype.card ι := by
      have hsub : P.support ⊆ Finset.univ.image e := by
        intro d hd
        by_contra hn
        have hzero : P.coeff d = 0 := by
          simp only [P, finsetSum_coeff, coeff_monomial]
          apply Finset.sum_eq_zero
          intro i _
          have ne : d ≠ e i := fun h => hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
          simp [Ne.symm ne]
        exact (Polynomial.mem_support_iff.mp hd) hzero
      exact le_trans (Finset.card_le_card hsub) (by simp [Finset.card_image_of_injective _ he])
    by_cases pz : P = 0
    · funext j
      have hj := coeff_at j
      simp [pz] at hj
      exact hj.symm
    · let s := Finset.univ.image x
      have hc : s.card = Fintype.card ι := by simp [s, Finset.card_image_of_injective _ hx]
      have hp : ∀ a ∈ s, 0 < a := by
        intro a ha; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact pos i
      have hz : ∀ a ∈ s, P.eval a = 0 := by
        intro a ha; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        have hh := congrFun hu i
        simpa [P, M, Matrix.mulVec, dotProduct, mul_comm, Polynomial.eval_finsetSum] using hh
      have hlt := positive_nodes_lt_support P pz s hp hz
      omega
  have inj : Function.Injective M.mulVec := by
    intro v w hv
    apply sub_eq_zero.mp
    exact ker _ (by rw [Matrix.mulVec_sub, hv, sub_self])
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp inj))

#print axioms positive_generalized_vandermonde
#print axioms variation_add_one_le_support
#print axioms positive_nodes_lt_support
end GeneralizedVandermonde
