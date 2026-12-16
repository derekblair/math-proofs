import HasseTable

/-! Reordering the equations multiplies both determinants by
the same sign. This lets us compute with any enumeration of the
rows, even when the finite types have no distinguished order. -/
namespace HasseCounting.Exec

variable {U V : Type} [Fintype U] [DecidableEq U]

def quotient (A : U → V → ℚ) (b : V → ℚ) (e : U ≃ V) (i : U) : ℚ :=
  let B : Matrix U U ℚ := fun j k => A k (e j)
  (B.updateCol i (b ∘ e)).det / B.det

theorem quotient_same (A : U → V → ℚ) (b : V → ℚ) (e f : U ≃ V) :
    quotient A b e = quotient A b f := by
  let σ := e.trans f.symm
  let B : Matrix U U ℚ := fun j k => A k (f j)
  have perm : (fun j k => A k (e j) : Matrix U U ℚ) = B.submatrix σ id := by
    ext j k
    change A k (e j) = A k (f (f.symm (e j)))
    rw [Equiv.apply_symm_apply]
  funext i
  have col : (B.submatrix σ id).updateCol i (b ∘ e) =
      (B.updateCol i (b ∘ f)).submatrix σ id := by
    ext j k
    simp [Matrix.updateCol_apply,σ]
  unfold quotient
  dsimp only
  rw [perm,col,Matrix.det_permute,Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,B]

variable [Fintype V] [DecidableEq V]

def reorder (card : Fintype.card U = Fintype.card V)
    (A : U → V → ℚ) (b : V → ℚ) : U → ℚ :=
  Trunc.lift (quotient A b) (quotient_same A b) (Fintype.truncEquivOfCardEq card)

theorem reorder_eq (card : Fintype.card U = Fintype.card V)
    (A : U → V → ℚ) (b : V → ℚ) (e : U ≃ V) :
    reorder card A b = quotient A b e := by
  unfold reorder
  rw [Subsingleton.elim (Fintype.truncEquivOfCardEq card) (Trunc.mk e),Trunc.lift_mk]

omit [Fintype U] [Fintype V] in
theorem reorder_any (e : U ≃ V) (w u : Fintype U) (v : Fintype V)
    (h : @Fintype.card U u = @Fintype.card V v) (A : U → V → ℚ) (b : V → ℚ) :
    @reorder U V u _ v _ h A b = @quotient U V w _ A b e := by
  rw [Subsingleton.elim w u]
  exact reorder_eq h A b e

end HasseCounting.Exec
