import GramResidual
open scoped BigOperators
open Finset
namespace StencilPSD
theorem integer_rounded_gram_psd {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (q : Matrix A A ℤ) (U : A→B→ℤ) (scale delta c : ℤ)
    (hs : 0<scale) (hc : 0≤c) (hd : c*(Fintype.card A:ℤ)≤delta)
    (hq : ∀ i j,q i j=q j i)
    (he : ∀ i j, |scale*q i j-(∑ b : B,U i b*U j b)-(if i=j then delta else 0)|≤c) :
    Matrix.PosSemidef (fun i j : A => (q i j:ℝ)) := by
  let Q : Matrix A A ℝ := fun i j=>(scale:ℝ)*(q i j:ℝ)
  let G : Matrix A A ℝ := fun i j=>∑ b : B,(U i b:ℝ)*(U j b:ℝ)
  let L : Matrix B A ℝ := fun b i=>(U i b:ℝ)
  have hGe : G=L.conjTranspose*L := by
    ext i j
    rw [Matrix.mul_apply]
    rfl
  have hG : G.PosSemidef := by rw [hGe]; exact Matrix.posSemidef_conjTranspose_mul_self L
  have hQ : Q.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    change (scale:ℝ)*(q j i:ℝ)=(scale:ℝ)*(q i j:ℝ)
    rw [hq j i]
  have hreal : ∀ i j,|Q i j-G i j-(if i=j then (delta:ℝ) else 0)|≤(c:ℝ) := by
    intro i j
    have h := he i j
    have hcast : ((|scale*q i j-(∑ b : B,U i b*U j b)-(if i=j then delta else 0)|:ℤ):ℝ)≤(c:ℝ) := by exact_mod_cast h
    push_cast at hcast
    exact hcast
  have hcR : 0≤(c:ℝ) := by exact_mod_cast hc
  have hdR : (c:ℝ)*(Fintype.card A:ℝ)≤(delta:ℝ) := by exact_mod_cast hd
  have hp := symmetric_residual_psd Q G hG hQ (delta:ℝ) (c:ℝ) hcR hdR hreal
  have hsc : 0<(scale:ℝ) := by exact_mod_cast hs
  have h := hp.smul (inv_nonneg.mpr (le_of_lt hsc))
  have hEq : ((fun i j : A => (q i j:ℝ)) : Matrix A A ℝ)=(scale:ℝ)⁻¹ • Q := by
    ext i j
    change (q i j:ℝ)=(scale:ℝ)⁻¹*((scale:ℝ)*(q i j:ℝ))
    field_simp
  rw [hEq]
  exact h
end StencilPSD
#print axioms StencilPSD.integer_rounded_gram_psd
