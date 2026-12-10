import Mathlib
namespace CyclicCompletion
def covers (v : Fin 3 × Fin 3) (l : Fin 3 × Fin 2) : Bool :=
  decide (v.1 = l.1 ∨ ((v.1.val + 1) % 3 = l.1.val ∧ v.2.val = l.2.val + 1))
theorem two_types_miss_leaf : ∀ v w : Fin 3 × Fin 3,
    ∃ l : Fin 3 × Fin 2, covers v l = false ∧ covers w l = false := by decide
theorem support_fits : ∀ s : Finset (Fin 3 × Fin 2), s.card ≤ 2 →
    ∃ v : Fin 3 × Fin 3, ∀ l ∈ s, covers v l = true := by decide
theorem completion_preserves_lower_bound {V : Type} (owner : V → Fin 3 × Fin 3)
    (adj : V → Fin 3 × Fin 2 → Prop)
    (h : ∀ v l, adj v l → covers (owner v) l = true) :
    ∀ v w : V, ∃ l, ¬ adj v l ∧ ¬ adj w l := by
  intro v w
  obtain ⟨l, hv, hw⟩ := two_types_miss_leaf (owner v) (owner w)
  exact ⟨l, fun a => by have := h v l a; simp_all, fun a => by have := h w l a; simp_all⟩
abbrev L := Fin 3 × Fin 2
noncomputable def centerOwner {C : Type} (support : C → Finset L)
    (hs : ∀ c, (support c).card ≤ 2) (c : C) : Fin 3 × Fin 3 :=
  Classical.choose (support_fits (support c) (hs c))
noncomputable def owner {C : Type} (support : C → Finset L)
    (hs : ∀ c, (support c).card ≤ 2) : L ⊕ C → Fin 3 × Fin 3
  | .inl l => (l.1, 0)
  | .inr c => centerOwner support hs c
def originalLeaf {C : Type} (support : C → Finset L) : L ⊕ C → L → Prop
  | .inl l, k => l = k
  | .inr c, k => k ∈ support c
noncomputable def completedLeaf {C : Type} (support : C → Finset L)
    (hs : ∀ c, (support c).card ≤ 2) (v : L ⊕ C) (l : L) : Prop :=
  originalLeaf support v l ∨ (owner support hs v).1 = l.1
theorem completed_misses {C : Type} (support : C → Finset L)
    (hs : ∀ c, (support c).card ≤ 2) :
    ∀ v w : L ⊕ C, ∃ l : L, ¬ completedLeaf support hs v l ∧ ¬ completedLeaf support hs w l := by
  apply completion_preserves_lower_bound (owner support hs) (completedLeaf support hs)
  intro v l h
  rcases h with h | h
  · cases v with
    | inl k =>
      change k = l at h
      subst k
      simp [owner, covers]
    | inr c =>
      exact Classical.choose_spec (support_fits (support c) (hs c)) l h
  · simp [covers, h]
#print axioms completed_misses
#print axioms completion_preserves_lower_bound
end CyclicCompletion
