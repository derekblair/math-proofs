import Mathlib

namespace TypedCoreRecognition

theorem directedTriangle {V : Type*} (f g : V → ℤ) (x y z : V) :
    (f x + g y) + (f y + g z) + (f z + g x) =
    (f x + g z) + (f z + g y) + (f y + g x) := by ring

theorem rectangle {V : Type*} (f g : V → ℤ) (x y u v : V) :
    (f x + g u) + (f y + g v) = (f x + g v) + (f y + g u) := by ring

/-- A retained row choosing any feasible type forces deletion of the
distinguished conflicting column for that type. -/
theorem branchesCover {V I : Type*} (D : Set V) (row : V) (witness : I → V)
    (feasible : row ∉ D → ∃ i, witness i ∈ D) :
    row ∈ D ∨ ∃ i, witness i ∈ D := by
  by_cases h : row ∈ D
  · exact Or.inl h
  · exact Or.inr (feasible h)

theorem incompatibleColumnForcesDeletion {V I : Type*} (D : Set V)
    (row : V) (actual : V → ℤ) (prototype : I → V → ℤ) (witness : I → V)
    (bad : ∀ i, actual (witness i) ≠ prototype i (witness i))
    (good : row ∉ D → ∃ i, ∀ v ∉ D, actual v = prototype i v) :
    row ∈ D ∨ ∃ i, witness i ∈ D := by
  apply branchesCover D row witness
  intro h
  obtain ⟨i, hi⟩ := good h
  refine ⟨i, ?_⟩
  by_contra hv
  exact bad i (hi _ hv)

#print axioms directedTriangle
#print axioms rectangle
#print axioms incompatibleColumnForcesDeletion
end TypedCoreRecognition
