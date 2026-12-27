import MathProofs.HasseJump.StarLift
import MathProofs.HasseJump.Intervals

/-! # Simultaneous width bounds from the same deletion list

The ancestors of a survivor are itself, its centre and the ordered anchors.
For the path, each centre gets a disjoint block of times. Its leaves
occupy individual points in that block. The anchors are present throughout.
-/

namespace HasseJump.StarDeletion
open Finset HasseTreedepth

variable {n : ℕ} {G : Fin n → Fin n → Prop} {A : Finset (Fin n)}
    (D : StarDeletion G A)

private def above (x y : Fin n) : Prop :=
  x = y ∨ (y ∈ A ∧ (x ∉ A ∨ y ≤ x)) ∨ (x ∉ A ∧ y = D.center x)

private theorem above_trans {x y z : Fin n} (a : D.above x y) (b : D.above y z) :
    D.above x z := by
  rcases a with rfl | ⟨hy,hx⟩ | ⟨hx,rfl⟩
  · exact b
  · rcases b with rfl | ⟨hz,le⟩ | ⟨bad,_⟩
    · exact Or.inr (Or.inl ⟨hy,hx⟩)
    · exact Or.inr (Or.inl ⟨hz,hx.imp_right ((le.resolve_left (not_not.mpr hy)).trans ·)⟩)
    · exact (bad hy).elim
  · rcases b with rfl | ⟨hz,_⟩ | ⟨_,eq⟩
    · exact Or.inr (Or.inr ⟨hx,rfl⟩)
    · exact Or.inr (Or.inl ⟨hz,Or.inl hx⟩)
    · exact Or.inr (Or.inr ⟨hx,eq.trans (D.fixed x hx)⟩)

private theorem above_anti {x y : Fin n} (a : D.above x y) (b : D.above y x) :
    x = y := by
  rcases a with eq | ⟨hy,hx⟩ | ⟨hx,rfl⟩
  · exact eq
  · rcases b with eq | ⟨mem,le⟩ | ⟨bad,_⟩
    · exact eq.symm
    · exact le_antisymm (le.resolve_left (not_not.mpr hy)) (hx.resolve_left (not_not.mpr mem))
    · exact (bad hy).elim
  · rcases b with eq | ⟨mem,_⟩ | ⟨_,eq⟩
    · exact eq.symm
    · exact (hx mem).elim
    · exact eq.trans (D.fixed x hx)

private theorem above_linear {x y z : Fin n} (a : D.above x y) (b : D.above x z) :
    D.above y z ∨ D.above z y := by
  rcases a with rfl | ⟨hy,u⟩ | ⟨hx,rfl⟩
  · exact Or.inl b
  · rcases b with rfl | ⟨hz,_⟩ | ⟨hx,rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hy,u⟩))
    · rcases le_total z y with h|h
      · exact Or.inl (Or.inr (Or.inl ⟨hz,Or.inr h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hy,Or.inr h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hy,Or.inl (D.survives _ hx)⟩))
  · rcases b with eq | ⟨hz,_⟩ | ⟨_,eq⟩
    · subst z
      exact Or.inr (Or.inr (Or.inr ⟨hx,rfl⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨hz,Or.inl (D.survives _ hx)⟩))
    · exact Or.inl (Or.inl eq.symm)

include D

theorem depth : TreedepthLE G (A.card+2) := by
  classical
  suffices ∃ F : ElimForest (Fin n) G (A.card+2), ∀ x y, Anc F.parent x y ↔ D.above x y from
    ⟨this.choose⟩
  refine forest_of_order D.above (fun _ => Or.inl rfl) D.above_trans D.above_anti
    D.above_linear ?_ ?_
  · intro x y e
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · rcases le_total y x with le|le
        · exact Or.inl (Or.inr (Or.inl ⟨hy,Or.inr le⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hx,Or.inr le⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hx,Or.inl hy⟩))
    by_cases hy : y ∈ A
    · exact Or.inl (Or.inr (Or.inl ⟨hy,Or.inl hx⟩))
    obtain ⟨same,h|h⟩ := D.edge x y hx hy e
    · exact Or.inr (Or.inr (Or.inr ⟨hy,h.trans same⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨hx,h.trans same.symm⟩))
  · intro x s h
    have sub : s ⊆ insert x (insert (D.center x) A) := by
      intro y hy
      rw [mem_insert,mem_insert]
      rcases h y hy with e | m | c
      · exact Or.inl e.symm
      · exact Or.inr (Or.inr m.1)
      · exact Or.inr (Or.inl c.2)
    have a := card_insert_le x (insert (D.center x) A)
    have b := card_insert_le (D.center x) A
    exact (card_le_card sub).trans (by omega)

end HasseJump.StarDeletion
