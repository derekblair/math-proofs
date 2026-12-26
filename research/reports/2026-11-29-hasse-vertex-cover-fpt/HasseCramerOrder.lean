import HasseFrameSolve

/-! A common order change on the original and replaced systems
preserves exact division. Only their common sign can change. -/
namespace HasseCounting.FrameSolve

variable {U V : Type} [Fintype U] [DecidableEq U]

theorem commonSign (a : U → V → ℤ) (b : V → ℤ) (i : U) (e f : U ≃ V) :
    let A : Matrix U U ℤ := Matrix.of fun j k => a k (e j)
    let B : Matrix U U ℤ := Matrix.of fun j k => a k (f j)
    let C := A.updateCol i (b ∘ e)
    let D := B.updateCol i (b ∘ f)
    (A.det = B.det ∧ C.det = D.det) ∨ (A.det = -B.det ∧ C.det = -D.det) := by
  intro A B C D
  let σ := e.trans f.symm
  have row : A = B.submatrix σ id := by
    ext j k
    change a k (e j) = a k (f (f.symm (e j)))
    rw [Equiv.apply_symm_apply]
  have col : C = D.submatrix σ id := by
    unfold C D
    rw [row]
    ext j k
    simp [Matrix.updateCol_apply,σ]
  rw [row,col,Matrix.det_permute,Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

theorem orderedExact (a : U → V → ℤ) (b : V → ℤ) (i : U) (e f : U ≃ V) (l y : ℤ) :
    let A : Matrix U U ℤ := Matrix.of fun j k => a k (e j)
    let B : Matrix U U ℤ := Matrix.of fun j k => a k (f j)
    l * B.det ≠ 0 → (B.updateCol i (b ∘ f)).det = y * (l * B.det) →
      l * A.det ≠ 0 ∧ (A.updateCol i (b ∘ e)).det = y * (l * A.det) ∧ |A.det| = |B.det| := by
  intro A B nz eq
  rcases commonSign a b i e f with ⟨h,g⟩|⟨h,g⟩
  · exact ⟨by rwa [h],by rw [g,eq,h],by rw [h]⟩
  · exact ⟨by rw [h,mul_neg]; exact neg_ne_zero.mpr nz,
      by rw [g,eq,h,mul_neg,mul_neg],by rw [h,abs_neg]⟩

end HasseCounting.FrameSolve
