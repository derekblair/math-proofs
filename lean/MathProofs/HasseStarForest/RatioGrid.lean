import MathProofs.HasseStarForest.OrderedIntegral
import MathProofs.HasseStarForest.FiniteFieldQuadrature

namespace HasseStarForest.OrderedIntegral
open Finset FiniteFieldQuadrature
open scoped Polynomial
noncomputable section
variable {K n p : ℕ} [Fact p.Prime]

def ratios (u : Fin K → ZMod p) (i : Fin K) := ∏ t, if i ≤ t then u t else 1

theorem ratio_product (u : Fin K → ZMod p) (a : Fin K → ℕ) :
    (∏ t, u t ^ (t.val + prefixSum a t)) =
      (∏ t, u t ^ t.val) * ∏ i, ratios u i ^ a i := by
  simp only [pow_add, prod_mul_distrib]
  congr 1
  unfold ratios
  simp_rw [← prod_pow]
  rw [prod_comm (f := fun i t => (if i ≤ t then u t else 1) ^ a i)]
  refine prod_congr rfl fun t _ => ?_
  have he : Iic t = univ.filter (fun i => i ≤ t) := by ext; simp
  rw [prefixSum, he, ← prod_pow_eq_pow_sum, prod_filter]
  exact prod_congr rfl fun i _ => by split <;> simp_all

theorem ratio_degree (a : Fin K → ℕ) (ha : K + ∑ i, a i ≤ n) (t : Fin K) :
    t.val + prefixSum a t < n := by
  have h : prefixSum a t ≤ ∑ i, a i := sum_le_sum_of_subset (subset_univ _)
  omega

/-- Direct grid formula for an ordered moment. No comparison of field
coordinates or division by grid values is needed. -/
theorem ratio_grid (hp : n < p) (f : MvPolynomial (Fin K) (ZMod p))
    (hf : ∀ a ∈ f.support, K + ∑ i, a i ≤ n) :
    (∑ a ∈ f.support, f.coeff a * monoDen a) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin K => range n),
        (∏ i, weight p n (x i)) * ((∏ t, (x t : ZMod p)^t.val) *
          MvPolynomial.eval (ratios (fun i => (x i : ZMod p))) f) := by
  have h := tensorSumQuadrature (I := Fin K) hp f.support f.coeff
    (fun a t => (Polynomial.X : (ZMod p)[X]) ^ (t.val + prefixSum a t))
    (fun a ha t => (Polynomial.natDegree_X_pow_le _).trans_lt (ratio_degree a (hf a ha) t))
  simp only [moment_x_pow, Polynomial.eval_pow, Polynomial.eval_X] at h
  have shift (a : Fin K → ℕ) (t : Fin K) :
      t.val + 1 + prefixSum a t = t.val + prefixSum a t + 1 := by omega
  simp only [monoDen, shift]
  refine h.trans (sum_congr rfl fun x _ => congrArg (_ * ·) ?_)
  rw [MvPolynomial.eval_eq', mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [ratio_product (fun i => (x i : ZMod p)) a]
  ring

end
end HasseStarForest.OrderedIntegral
