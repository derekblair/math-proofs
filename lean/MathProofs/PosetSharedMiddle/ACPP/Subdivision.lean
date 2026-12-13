import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Bernstein coefficients, and changing the two bodies of a volume polynomial

A binary form `F(A, B) = ∑_{j ≤ m} C(m, j) A^{m-j} B^j W_j` is written here with binomial
coefficients, as the volume polynomial `vol(A K + B L)` of two bodies is.

* `bernstein_coeff_eq`: the coefficients `W_j` are determined by the values
  `F(1 - c, c)` for `0 < c < 1`.
* `sum_subdivCoeff`: for `ε ∈ ℝ`, the substitution `A = (1 - ε) a + ε b`, `B = ε a + (1 - ε) b`
  gives another such form `∑_{i ≤ m} C(m, i) a^{m-i} b^i V_i(ε)`. For two bodies `K`, `L` it
  is the volume polynomial of the pair `K_ε = (1 - ε) K + ε L`, `L_ε = ε K + (1 - ε) L`.
* `subdivCoeff_zero`, `mul_le_sq_of_subdivCoeff`: the coefficients `V_i(ε) = subdivCoeff m W ε i`
  are polynomials in `ε` with `V_i(0) = W_i`. So if `V_{i-1}(ε) V_{i+1}(ε) ≤ V_i(ε)²` for all
  `0 < ε < 1`, then `W_{i-1} W_{i+1} ≤ W_i²`, by continuity at `ε = 0`.

`V_i(ε)` is read off from the polynomial `Q = ∑_j C(m, j) W_j ((1 - X) + X Y)^{m-j}
(X + (1 - X) Y)^j` in two variables (`subdivPoly`, in `ℝ[X][Y]`): `V_i(ε)` is the coefficient
of `Y^i`, evaluated at `X = ε`, divided by `C(m, i)`.
-/

namespace PosetSharedMiddle

open Polynomial Finset

/-- **Bernstein coefficients are unique**: if
`∑_{j ≤ m} C(m, j) (1 - c)^{m-j} c^j V_j = ∑_{j ≤ m} C(m, j) (1 - c)^{m-j} c^j W_j` for all
`0 < c < 1`, then `V_j = W_j` for `j ≤ m`. (Divide by `(1 - c)^m`: the polynomial
`∑ C(m, j) (V_j - W_j) μ^j` vanishes at every `μ = c / (1 - c) > 0`.) -/
theorem bernstein_coeff_eq {m : ℕ} {V W : ℕ → ℝ}
    (h : ∀ c ∈ Set.Ioo (0 : ℝ) 1,
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (1 - c) ^ (m - j) * c ^ j * V j =
        ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (1 - c) ^ (m - j) * c ^ j * W j) :
    ∀ j ≤ m, V j = W j := by
  let p : Polynomial ℝ :=
    ∑ j ∈ range (m + 1), Polynomial.C ((m.choose j : ℝ) * (V j - W j)) * Polynomial.X ^ j
  have hroot : ∀ μ : ℝ, 0 < μ → p.IsRoot μ := by
    intro μ hμ
    have h1μ : 0 < 1 + μ := by linarith
    have hc : μ / (1 + μ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hμ h1μ, (div_lt_one h1μ).mpr (by linarith)⟩
    have hsub : 1 - μ / (1 + μ) = 1 / (1 + μ) := by
      field_simp
      ring
    have key : ∀ j ∈ range (m + 1), (m.choose j : ℝ) * (V j - W j) * μ ^ j =
        (1 + μ) ^ m * ((m.choose j : ℝ) * (1 - μ / (1 + μ)) ^ (m - j) * (μ / (1 + μ)) ^ j * V j -
          (m.choose j : ℝ) * (1 - μ / (1 + μ)) ^ (m - j) * (μ / (1 + μ)) ^ j * W j) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (1 + μ) ^ m = (1 + μ) ^ (m - j) * (1 + μ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjm]
      rw [hsub, hpow, div_pow, div_pow, one_pow]
      field_simp
    simp only [Polynomial.IsRoot, p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_sub_distrib, h _ hc, sub_self,
      mul_zero]
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.Ioi_infinite (0 : ℝ)).mono fun μ hμ => hroot μ hμ)
  intro j hj
  have hcoeff : p.coeff j = (m.choose j : ℝ) * (V j - W j) := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, Nat.lt_succ_of_le hj]
  rw [hp, Polynomial.coeff_zero] at hcoeff
  have hch : (m.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have := (mul_eq_zero.mp hcoeff.symm).resolve_left hch
  linarith

/-- `Q = ∑_{j ≤ m} C(m, j) W_j ((1 - X) + X Y)^{m-j} (X + (1 - X) Y)^j` in `ℝ[X][Y]`. -/
noncomputable def subdivPoly (m : ℕ) (W : ℕ → ℝ) : Polynomial (Polynomial ℝ) :=
  ∑ j ∈ range (m + 1), C (C ((m.choose j : ℝ) * W j)) *
    (C (1 - (X : Polynomial ℝ)) + C (X : Polynomial ℝ) * X) ^ (m - j) *
    (C (X : Polynomial ℝ) + C (1 - (X : Polynomial ℝ)) * X) ^ j

/-- `V_i(ε)`: the coefficient of `Y^i` in `Q`, evaluated at `X = ε`, divided by `C(m, i)`. -/
noncomputable def subdivCoeff (m : ℕ) (W : ℕ → ℝ) (ε : ℝ) (i : ℕ) : ℝ :=
  ((subdivPoly m W).coeff i).eval ε / m.choose i

/-- `Q` at `X = ε`: `∑_j C(m, j) W_j ((1 - ε) + ε Y)^{m-j} (ε + (1 - ε) Y)^j`. -/
theorem map_subdivPoly (m : ℕ) (W : ℕ → ℝ) (ε : ℝ) :
    (subdivPoly m W).map (evalRingHom ε) =
      ∑ j ∈ range (m + 1), C ((m.choose j : ℝ) * W j) *
        (C (1 - ε) + C ε * X) ^ (m - j) * (C ε + C (1 - ε) * X) ^ j := by
  simp [subdivPoly, Polynomial.map_sum]

/-- `(p + q Y)^k` has degree at most `k`. -/
theorem natDegree_linear_pow_le (p q : ℝ) (k : ℕ) :
    ((C p + C q * X : Polynomial ℝ) ^ k).natDegree ≤ k :=
  calc _ ≤ k * (C p + C q * X : Polynomial ℝ).natDegree := natDegree_pow_le
    _ ≤ k * 1 := Nat.mul_le_mul_left k (by rw [add_comm]; exact natDegree_linear_le)
    _ = k := mul_one k

/-- `Q` at `X = ε` has degree at most `m` in `Y`. -/
theorem natDegree_map_subdivPoly_le (m : ℕ) (W : ℕ → ℝ) (ε : ℝ) :
    ((subdivPoly m W).map (evalRingHom ε)).natDegree ≤ m := by
  rw [map_subdivPoly]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h1 : (C ((m.choose j : ℝ) * W j) * (C (1 - ε) + C ε * X) ^ (m - j)).natDegree ≤ m - j := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact natDegree_linear_pow_le _ _ _
  calc _ ≤ _ := natDegree_mul_le
    _ ≤ (m - j) + j := add_le_add h1 (natDegree_linear_pow_le _ _ _)
    _ = m := Nat.sub_add_cancel hjm

/-- `Q` at `X = ε`, `Y = t`. -/
theorem eval_map_subdivPoly (m : ℕ) (W : ℕ → ℝ) (ε t : ℝ) :
    ((subdivPoly m W).map (evalRingHom ε)).eval t =
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * W j *
        ((1 - ε) + ε * t) ^ (m - j) * (ε + (1 - ε) * t) ^ j := by
  rw [map_subdivPoly]
  simp [eval_finsetSum]

/-- **The substitution**: for `a ≠ 0`,
`∑_i C(m, i) a^{m-i} b^i V_i(ε) = ∑_j C(m, j) ((1 - ε) a + ε b)^{m-j} (ε a + (1 - ε) b)^j W_j`. -/
theorem sum_subdivCoeff (m : ℕ) (W : ℕ → ℝ) (ε : ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∑ i ∈ range (m + 1), (m.choose i : ℝ) * a ^ (m - i) * b ^ i * subdivCoeff m W ε i =
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * ((1 - ε) * a + ε * b) ^ (m - j) *
        (ε * a + (1 - ε) * b) ^ j * W j := by
  set q := (subdivPoly m W).map (evalRingHom ε) with hq
  have hcoeff : ∀ i, ((subdivPoly m W).coeff i).eval ε = q.coeff i := fun i => by
    rw [hq, coeff_map, coe_evalRingHom]
  have hdeg : q.natDegree < m + 1 := Nat.lt_succ_of_le (natDegree_map_subdivPoly_le m W ε)
  have hpow : ∀ k ≤ m, a ^ m = a ^ (m - k) * a ^ k := fun k hk => by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hL : ∑ i ∈ range (m + 1), (m.choose i : ℝ) * a ^ (m - i) * b ^ i * subdivCoeff m W ε i =
      a ^ m * q.eval (b / a) := by
    rw [eval_eq_sum_range' hdeg, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hch : (m.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos him).ne'
    rw [subdivCoeff, hcoeff, div_pow, hpow i him]
    field_simp
  rw [hL, eval_map_subdivPoly, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have e1 : (1 - ε) * a + ε * b = a * ((1 - ε) + ε * (b / a)) := by
    field_simp
  have e2 : ε * a + (1 - ε) * b = a * (ε + (1 - ε) * (b / a)) := by
    field_simp
  rw [e1, e2, mul_pow, mul_pow, hpow j hjm]
  ring

/-- `V_i(0) = W_i` for `i ≤ m`. -/
theorem subdivCoeff_zero (m : ℕ) (W : ℕ → ℝ) {i : ℕ} (hi : i ≤ m) :
    subdivCoeff m W 0 i = W i := by
  have hq : (subdivPoly m W).map (evalRingHom 0) =
      ∑ j ∈ range (m + 1), C ((m.choose j : ℝ) * W j) * X ^ j := by
    rw [map_subdivPoly]
    refine sum_congr rfl fun j _ => ?_
    simp
  have hcoeff : ((subdivPoly m W).coeff i).eval 0 = (m.choose i : ℝ) * W i := by
    rw [← coe_evalRingHom, ← coeff_map, hq, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, Nat.lt_succ_of_le hi]
  have hch : (m.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  rw [subdivCoeff, hcoeff]
  field_simp

/-- `V_i(ε)` is continuous in `ε` (a polynomial). -/
theorem continuous_subdivCoeff (m : ℕ) (W : ℕ → ℝ) (i : ℕ) :
    Continuous fun ε => subdivCoeff m W ε i :=
  (Polynomial.continuous _).div_const _

/-- **The limit `ε → 0`**: if `V_{i-1}(ε) V_{i+1}(ε) ≤ V_i(ε)²` for all `0 < ε < 1`, then
`W_{i-1} W_{i+1} ≤ W_i²`. -/
theorem mul_le_sq_of_subdivCoeff (m : ℕ) (W : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      subdivCoeff m W ε (i - 1) * subdivCoeff m W ε (i + 1) ≤ subdivCoeff m W ε i ^ 2) :
    W (i - 1) * W (i + 1) ≤ W i ^ 2 := by
  have hclosed : IsClosed {ε : ℝ |
      subdivCoeff m W ε (i - 1) * subdivCoeff m W ε (i + 1) ≤ subdivCoeff m W ε i ^ 2} :=
    isClosed_le ((continuous_subdivCoeff m W _).mul (continuous_subdivCoeff m W _))
      ((continuous_subdivCoeff m W _).pow 2)
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hmem := hclosed.closure_subset_iff.mpr h h0
  simp only [Set.mem_ofPred_eq] at hmem
  rwa [subdivCoeff_zero m W (by omega : i - 1 ≤ m), subdivCoeff_zero m W him,
    subdivCoeff_zero m W (by omega : i ≤ m)] at hmem

end PosetSharedMiddle
