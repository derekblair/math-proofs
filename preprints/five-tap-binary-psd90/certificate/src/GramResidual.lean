import GramPSD
open scoped BigOperators
open Finset
namespace StencilPSD
theorem abs_mul_le_half_squares (x y : ℝ) : |x*y| ≤ (x^2+y^2)/2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
theorem quadratic_abs_bound {A : Type*} [Fintype A]
    (E : Matrix A A ℝ) (c : ℝ) (hc : 0≤c)
    (hE : ∀ i j,|E i j|≤c) (x : A→ℝ) :
    -(c*(Fintype.card A:ℝ)*(∑ i,x i^2)) ≤ ∑ i : A,∑ j : A,E i j*x i*x j := by
  have hl (i j : A) : -(c*((x i)^2+(x j)^2)/2) ≤ E i j*x i*x j := by
    have h1 : |E i j*(x i*x j)| ≤ c*((x i)^2+(x j)^2)/2 := by
      rw [abs_mul]
      calc
        _ ≤ c*|x i*x j| := mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _)
        _ ≤ c*((x i)^2+(x j)^2)/2 := by
          have h := mul_le_mul_of_nonneg_left (abs_mul_le_half_squares (x i) (x j)) hc
          linarith
    have h2 := neg_abs_le (E i j*(x i*x j))
    rw [mul_assoc]
    linarith
  have he : (∑ i : A,∑ j : A,-(c*((x i)^2+(x j)^2)/2)) =
      -(c*(Fintype.card A:ℝ)*(∑ i,x i^2)) := by
    simp only [mul_add,add_div,neg_add,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_div]
    ring
  rw [←he]
  exact sum_le_sum (fun i _=>sum_le_sum (fun j _=>hl i j))
theorem symmetric_residual_psd {A : Type*} [Fintype A] [DecidableEq A]
    (Q : Matrix A A ℝ) (G : Matrix A A ℝ) (hG : G.PosSemidef)
    (hQ : Q.IsHermitian) (delta c : ℝ) (hc : 0≤c)
    (hd : c*(Fintype.card A:ℝ)≤delta)
    (he : ∀ i j, |Q i j-G i j-(if i=j then delta else 0)|≤c) :
    Q.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hQ,?_⟩
  intro x
  let E : Matrix A A ℝ := fun i j=>Q i j-G i j-(if i=j then delta else 0)
  have hE := quadratic_abs_bound E c hc he x
  have hGp := psd_to_quadratic G hG x
  have hdiag : (∑ i : A,∑ j : A,(if i=j then delta else 0)*x i*x j) =
      delta*(∑ i : A,x i^2) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_eq_single i]
    · simp
      ring
    · intro j hj
      simp [Ne.symm hj]
  have hsum : (∑ i : A,∑ j : A,E i j*x i*x j) =
      (∑ i : A,∑ j : A,Q i j*x i*x j) -
      (∑ i : A,∑ j : A,G i j*x i*x j) -
      delta*(∑ i : A,x i^2) := by
    unfold E
    simp only [sub_mul,Finset.sum_sub_distrib,hdiag]
  rw [hsum] at hE
  have hn : 0≤∑ i : A,x i^2 := sum_nonneg (fun i _=>sq_nonneg _)
  have h := mul_le_mul_of_nonneg_right hd hn
  have hres : 0≤∑ i : A,∑ j : A,Q i j*x i*x j := by linarith
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
  convert hres using 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
end StencilPSD
#print axioms StencilPSD.quadratic_abs_bound
#print axioms StencilPSD.symmetric_residual_psd
