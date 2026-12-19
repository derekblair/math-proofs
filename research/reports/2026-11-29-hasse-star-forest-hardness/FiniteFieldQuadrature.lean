import Mathlib
import Mathlib.LinearAlgebra.Lagrange

open scoped Polynomial BigOperators

namespace FiniteFieldQuadrature

open Polynomial

/-- Apply any linear functional to the interpolating representation. -/
theorem linearQuadrature {F I : Type*} [Field F] [DecidableEq I]
    (L : F[X] →ₗ[F] F) (s : Finset I) (v : I → F) (hv : Set.InjOn v s)
    (f : F[X]) (hf : f.natDegree < s.card) :
    L f = ∑ i ∈ s, L (Lagrange.basis s v i) * f.eval (v i) := by
  have hd : f.degree < (s.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hf)
  have he := Lagrange.eq_interpolate hv hd
  calc
    L f = L (Lagrange.interpolate s v (fun i => f.eval (v i))) := congrArg L he
    _ = _ := by
      rw [Lagrange.interpolate_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [C_mul', map_smul]
      exact mul_comm _ _

/-- The formal definite integral moment, evaluated at endpoints 0 and 1.
When d+1 is a unit, the monomial X^d integrates to 1/(d+1). -/
noncomputable def moment (F : Type*) [Field F] : F[X] →ₗ[F] F :=
  Polynomial.lsum (fun d => ((d+1 : ℕ) : F)⁻¹ • LinearMap.id)

@[simp] theorem moment_monomial {F : Type*} [Field F] (d : ℕ) (a : F) :
    moment F (monomial d a) = ((d+1 : ℕ) : F)⁻¹ * a := by
  rw [moment, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · rfl
  · simp

@[simp] theorem moment_x_pow {F : Type*} [Field F] (d : ℕ) :
    moment F ((X : F[X])^d) = ((d+1 : ℕ) : F)⁻¹ := by
  rw [X_pow_eq_monomial, moment_monomial, mul_one]

theorem castNodesInjective {p n : ℕ} (h : n < p) :
    Set.InjOn (fun j : ℕ => (j : ZMod p)) (Finset.range n) := by
  intro a ha b hb eq
  have h₁ := Finset.mem_range.mp ha
  have h₂ := Finset.mem_range.mp hb
  have hz := (ZMod.natCast_eq_natCast_iff' a b p).mp eq
  rw [Nat.mod_eq_of_lt (h₁.trans h), Nat.mod_eq_of_lt (h₂.trans h)] at hz
  exact hz

theorem validDenominator {p n d : ℕ} (hp : n < p) (hd : d < n) :
    ((d+1 : ℕ) : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  intro hh
  have hh' := Nat.le_of_dvd (Nat.succ_pos d) hh
  omega

noncomputable def weight (p n : ℕ) [Fact p.Prime] (i : ℕ) : ZMod p :=
  moment (ZMod p) (Lagrange.basis (Finset.range n) (fun j : ℕ => (j : ZMod p)) i)

theorem finiteFieldQuadrature {p n : ℕ} [Fact p.Prime] (hp : n < p)
    (f : (ZMod p)[X]) (hf : f.natDegree < n) :
    moment (ZMod p) f = ∑ i ∈ Finset.range n, weight p n i * f.eval (i : ZMod p) := by
  exact linearQuadrature _ _ _ (castNodesInjective hp) f (by simpa using hf)

/-- Tensor product rule for a separable product, with one degree-n bound
per coordinate, not a total-degree constraint. -/
theorem tensorQuadrature {p n : ℕ} {I : Type*} [Fact p.Prime] [Fintype I] [DecidableEq I]
    (hp : n < p) (f : I → (ZMod p)[X]) (hf : ∀ i, (f i).natDegree < n) :
    (∏ i, moment (ZMod p) (f i)) =
      ∑ a ∈ Fintype.piFinset (fun _ : I => Finset.range n),
        ∏ i, weight p n (a i) * (f i).eval (a i : ZMod p) := by
  simp_rw [finiteFieldQuadrature hp _ (hf _)]
  exact Finset.prod_univ_sum _ _

/-- Finite linear combinations of separable tensors obey the same grid
rule. In particular, choose monomial powers for all the factors. -/
theorem tensorSumQuadrature {p n : ℕ} {I A : Type*} [Fact p.Prime] [Fintype I] [DecidableEq I]
    (hp : n < p) (s : Finset A) (c : A → ZMod p)
    (f : A → I → (ZMod p)[X]) (hf : ∀ a ∈ s, ∀ i, (f a i).natDegree < n) :
    (∑ a ∈ s, c a * ∏ i, moment (ZMod p) (f a i)) =
      ∑ x ∈ Fintype.piFinset (fun _ : I => Finset.range n),
        (∏ i, weight p n (x i)) *
          ∑ a ∈ s, c a * ∏ i, (f a i).eval (x i : ZMod p) := by
  classical
  calc
    _ = ∑ a ∈ s, c a * ∑ x ∈ Fintype.piFinset (fun _ : I => Finset.range n),
          ∏ i, weight p n (x i) * (f a i).eval (x i : ZMod p) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [tensorQuadrature hp _ (hf a ha)]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.prod_mul_distrib]
      ring

/-- Product formal moment of an actual multivariate polynomial, on the unit cube. -/
noncomputable def cubeMoment {I F : Type*} [Fintype I] [Field F]
    (f : MvPolynomial I F) : F :=
  ∑ a ∈ f.support, f.coeff a * ∏ i, ((a i+1 : ℕ) : F)⁻¹

theorem mvPolynomialQuadrature {p n : ℕ} {I : Type*}
    [Fact p.Prime] [Fintype I] [DecidableEq I]
    (hp : n < p) (f : MvPolynomial I (ZMod p))
    (hf : ∀ a ∈ f.support, ∀ i, a i < n) :
    cubeMoment f =
      ∑ a ∈ Fintype.piFinset (fun _ : I => Finset.range n),
        (∏ i, weight p n (a i)) * MvPolynomial.eval (fun i => (a i : ZMod p)) f := by
  have h := tensorSumQuadrature (I := I) hp f.support f.coeff
    (fun a i => (Polynomial.X : (ZMod p)[X]) ^ a i)
    (fun a ha i => (Polynomial.natDegree_X_pow_le _).trans_lt (hf a ha i))
  simpa only [cubeMoment, moment_x_pow, Polynomial.eval_pow, Polynomial.eval_X,
    MvPolynomial.eval_eq'] using h

end FiniteFieldQuadrature

#print axioms FiniteFieldQuadrature.linearQuadrature
#print axioms FiniteFieldQuadrature.moment_monomial
#print axioms FiniteFieldQuadrature.finiteFieldQuadrature
#print axioms FiniteFieldQuadrature.tensorSumQuadrature

#print axioms FiniteFieldQuadrature.mvPolynomialQuadrature
