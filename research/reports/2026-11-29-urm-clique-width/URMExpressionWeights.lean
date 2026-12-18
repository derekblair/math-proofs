import Mathlib

namespace URMExpressionWeights

variable {E V R : Type*} [DecidableEq V]

/-- Every covered endpoint has its role forced by its unique selected edge. -/
theorem annotation_unique (M : Finset E) (left right : E → V)
    (a b : E → R) {f g : V → R}
    (hf : ∀ e ∈ M, f (left e) = a e ∧ f (right e) = b e)
    (hg : ∀ e ∈ M, g (left e) = a e ∧ g (right e) = b e) :
    ∀ v ∈ M.image left ∪ M.image right, f v = g v := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact (hf e he).1.trans (hg e he).1.symm
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact (hf e he).2.trans (hg e he).2.symm

theorem objective_decomposition (M : Finset E) (left right : E → V)
    (hl : Set.InjOn left (M : Set E)) (hr : Set.InjOn right (M : Set E))
    (hd : Disjoint (M.image left) (M.image right))
    (role : V → R) (potential : V → R → ℤ) (w offset : E → ℤ)
    (hw : ∀ e ∈ M, w e = potential (left e) (role (left e)) +
      potential (right e) (role (right e)) + offset e) :
    (∑ e ∈ M, w e) =
      (∑ v ∈ M.image left ∪ M.image right, potential v (role v)) +
      ∑ e ∈ M, offset e := by
  rw [Finset.sum_union hd]
  rw [Finset.sum_image hl, Finset.sum_image hr]
  calc
    (∑ e ∈ M, w e) = ∑ e ∈ M,
        (potential (left e) (role (left e)) + potential (right e) (role (right e)) + offset e) :=
      Finset.sum_congr rfl hw
    _ = _ := by simp only [Finset.sum_add_distrib]

#print axioms annotation_unique
#print axioms objective_decomposition
end URMExpressionWeights
