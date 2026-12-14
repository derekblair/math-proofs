import MathProofs.TomarPencil.Catalog
import MathProofs.TomarPencil.Encoding

/-! The exact interface between the finite computation, the incidence proof,
and Tomar's external theorem. -/
namespace TomarPencil

variable {P L : Type*} [DecidableEq P] {A : Arc P L}

/-- No actual pencil can realize any of the listed sets of four projection masks. -/
theorem residual_exclusion (D : Pencil A) : ¬ D.Located Catalog.entries :=
  D.exclude_checked Catalog.verified

/-- The remaining census obligation includes normalization and exhaustive generation
of the projected masks. The finite compatibility check alone does not establish it. -/
def Complete (A : Arc P L) : Prop :=
  ∀ D : Pencil A, ¬ D.Concentrated → D.Located Catalog.entries

/-- Derive geometric coverage from a census of finite boards and abstract covers. -/
theorem complete_of_enumerated [DecidableEq L] (h : Enumerated P L Catalog.entries) :
    Complete A := fun D => D.located_of_enumerated h

theorem concentrated_of_complete (cover : Complete A) (D : Pencil A) :
    D.Concentrated := by
  by_contra h
  exact residual_exclusion D (cover D h)

/-- Conditional form of the actual-plane corollary. -/
theorem exclude_pencil [DecidableEq L] (cover : Complete A) (cap : A.LineCap) : IsEmpty (Pencil A) :=
  ⟨fun D => D.concentration_forces_third (concentrated_of_complete cover D) cap⟩

end TomarPencil
