import Std

namespace OrbitSpectrum
universe u
variable {α : Type u}

theorem strict_density_match (xs : List α) (A B : α → Bool)
    (h : xs.length < (xs.filter A).length + (xs.filter B).length) :
    ∃ x, x ∈ xs ∧ A x = true ∧ B x = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases ha : A x <;> cases hb : B x
    · simp only [List.filter_cons, ha, hb, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] at h
      obtain ⟨y, hy, hA, hB⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem x hy, hA, hB⟩
    · simp only [List.filter_cons, ha, hb, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h
      obtain ⟨y, hy, hA, hB⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem x hy, hA, hB⟩
    · simp only [List.filter_cons, ha, hb, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h
      obtain ⟨y, hy, hA, hB⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem x hy, hA, hB⟩
    · exact ⟨x, List.mem_cons_self, ha, hb⟩

theorem image_count (f : α → α) (xs : List α) (A : α → Bool) :
    ((xs.map f).filter A).length = (xs.filter (fun x => A (f x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : A (f x) <;> simp [h, ih]

theorem density_after_role_placement (source target : List α) (place : α → α)
    (A B : α → Bool) (hperm : (source.map place).Perm target)
    (lowA lowB : Nat)
    (hA : lowA ≤ (source.filter A).length)
    (hB : lowB ≤ (target.filter B).length)
    (hcross : source.length < lowA + lowB) :
    ∃ x, x ∈ source ∧ A x = true ∧ B (place x) = true := by
  have h : ((source.map place).filter B).length = (target.filter B).length :=
    (hperm.filter B).length_eq
  rw [image_count] at h
  exact strict_density_match source A (fun x => B (place x)) (by omega)

end OrbitSpectrum
