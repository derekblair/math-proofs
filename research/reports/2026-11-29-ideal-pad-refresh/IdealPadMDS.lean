import Mathlib

namespace IdealPadMDS
open Matrix

variable {F L : Type*} [Field F] {n : ℕ}

/-- The chosen-pad matrix has rows indexed by exponents and columns
indexed by selected labels. -/
def padMatrix (x : L → F) (select : Fin n → L) : Matrix (Fin n) (Fin n) F :=
  (vandermonde (x ∘ select)).transpose

theorem padMatrix_apply (x : L → F) (select : Fin n → L) (i j : Fin n) :
    padMatrix x select i j = x (select j) ^ i.val := rfl

theorem padMatrix_det_ne (x : L → F) (select : Fin n → L)
    (h : Function.Injective (x ∘ select)) : (padMatrix x select).det ≠ 0 := by
  rw [padMatrix, det_transpose]
  exact det_vandermonde_ne_zero_iff.mpr h

/-- Fixing the contributions of all other coordinates, the remaining
square Vandermonde system acts by a bijective affine transformation. -/
noncomputable def affinePadEquiv (x : L → F) (select : Fin n → L)
    (h : Function.Injective (x ∘ select)) (known : Fin n → F) :
    (Fin n → F) ≃ (Fin n → F) := by
  let A := padMatrix x select
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr (padMatrix_det_ne x select h)
  exact {
    toFun := fun u => A *ᵥ u + known
    invFun := fun y => A⁻¹ *ᵥ (y - known)
    left_inv := by
      intro u
      dsimp only
      rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ ha, one_mulVec]
    right_inv := by
      intro y
      dsimp only
      rw [mulVec_mulVec, mul_nonsing_inv _ ha, one_mulVec, sub_add_cancel]
  }

theorem unique_affine_pad (x : L → F) (select : Fin n → L)
    (h : Function.Injective (x ∘ select)) (known out : Fin n → F) :
    ∃! u : Fin n → F, padMatrix x select *ᵥ u + known = out := by
  let e := affinePadEquiv x select h known
  exact ⟨e.symm out, e.apply_symm_apply out, fun u hu =>
    e.injective (hu.trans (e.apply_symm_apply out).symm)⟩

/-- Distinct physical labels and distinct field encodings suffice. -/
theorem selected_labels_unique_affine_pad (x : L → F) (select : Fin n → L)
    (hx : Function.Injective x) (hselect : Function.Injective select)
    (known out : Fin n → F) :
    ∃! u : Fin n → F, padMatrix x select *ᵥ u + known = out :=
  unique_affine_pad x select (hx.comp hselect) known out

#print axioms padMatrix_det_ne
#print axioms affinePadEquiv
#print axioms selected_labels_unique_affine_pad
end IdealPadMDS
