import TensorPSD
open scoped BigOperators
open Finset
namespace StencilPSD

theorem integer_gram_psd {A B : Type*} [Fintype A] [Fintype B]
    (q : Matrix A A ℤ) (U : A→B→ℤ) (w : B→ℤ) (scale : ℤ)
    (hs : 0<scale) (hw : ∀ b,0 ≤ w b)
    (he : ∀ i j,scale*q i j=∑ b : B,w b*U i b*U j b) :
    Matrix.PosSemidef (fun i j : A => (q i j:ℝ)) := by
  let L : Matrix B A ℝ := fun b i=> Real.sqrt (w b:ℝ)*(U i b:ℝ)
  have hL := Matrix.posSemidef_conjTranspose_mul_self L
  have hsc : 0 < (scale:ℝ) := by exact_mod_cast hs
  have h := hL.smul (inv_nonneg.mpr (le_of_lt hsc))
  have hEq : ((fun i j : A => (q i j:ℝ)) : Matrix A A ℝ) = (scale:ℝ)⁻¹ • (L.conjTranspose*L) := by
    ext i j
    change (q i j:ℝ) = (scale:ℝ)⁻¹ * (L.conjTranspose*L) i j
    have heR : (scale:ℝ)*(q i j:ℝ)=∑ b : B,(w b:ℝ)*(U i b:ℝ)*(U j b:ℝ) := by
      exact_mod_cast he i j
    have heL : (L.conjTranspose*L) i j=∑ b : B,(w b:ℝ)*(U i b:ℝ)*(U j b:ℝ) := by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro b _
      simp only [L]
      have hsq : Real.sqrt (w b:ℝ)^2=(w b:ℝ) := Real.sq_sqrt (by exact_mod_cast hw b)
      calc
        Real.sqrt (w b:ℝ) * (U i b:ℝ) * (Real.sqrt (w b:ℝ)*(U j b:ℝ)) = Real.sqrt (w b:ℝ)^2 * (U i b:ℝ)*(U j b:ℝ) := by ring
        _ = _ := by rw [hsq]
    rw [heL,←heR]
    field_simp
  rw [hEq]
  exact h
end StencilPSD
#print axioms StencilPSD.integer_gram_psd
