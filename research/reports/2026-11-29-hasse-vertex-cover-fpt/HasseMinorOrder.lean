import HasseEnumeration

/-! The absolute determinant is independent of both enumerations.
This covers rectangular index types of equal cardinality. -/
namespace HasseCounting.Exec

variable {U V : Type} [Fintype U] [DecidableEq U]

def measured (A : Matrix U V ℚ) (f : U ≃ V) : ℚ :=
  |(A.submatrix id f).det|

theorem measured_same (A : Matrix U V ℚ) (f g : U ≃ V) :
    measured A f = measured A g := by
  have e : A.submatrix id f =
      (A.submatrix id g).submatrix (Equiv.refl U) (f.trans g.symm) := by
    ext i j
    simp
  unfold measured
  rw [e,Matrix.abs_det_submatrix_equiv_equiv]

variable [Fintype V] [DecidableEq V]

def absolute (h : Fintype.card U = Fintype.card V) (A : Matrix U V ℚ) : ℚ :=
  Trunc.lift (measured A) (measured_same A) (Fintype.truncEquivOfCardEq h)

theorem absolute_eq {W : Type} [Fintype W] [DecidableEq W]
    (h : Fintype.card U = Fintype.card V) (A : Matrix U V ℚ) (e : W ≃ U) (f : W ≃ V) :
    absolute h A = |(A.submatrix e f).det| := by
  unfold absolute
  rw [Subsingleton.elim (Fintype.truncEquivOfCardEq h) (Trunc.mk (e.symm.trans f)),
    Trunc.lift_mk,measured]
  have g : A.submatrix e f = (A.submatrix id (e.symm.trans f)).submatrix e e := by
    ext i j
    simp
  rw [g,Matrix.det_submatrix_equiv_self]

end HasseCounting.Exec
