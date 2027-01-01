import MathProofs.HasseJump.ExpressionBipartiteFork

/-! # Bounds on split copies and occupied colours

A separation in either direction along an ordered bipartite relation
forces pairwise distinct outside rows. We use three such relations,
one for each star and one connecting the stars.
-/

namespace HasseJump.Clique.Bipartite
open Finset Term

variable {V : Type} [DecidableEq V] {k : ℕ} {G : V → V → Prop}
  {t : Term V (Fin k)} {d : Bool}

/-- One direction of a split. The chosen endpoints can vary with i. -/
theorem split_bound (h : t.Context d G) (S : Finset ℕ) (u v : ℕ → V)
    (inside : ∀ i ∈ S, u i ∈ t.verts) (outside : ∀ i ∈ S, v i ∉ t.verts)
    (adj : ∀ i ∈ S, G (u i) (v i))
    (ordered : ∀ i ∈ S, ∀ j ∈ S, i < j → ¬ G (u j) (v i) ∨ ¬ G (u i) (v j)) :
    S.card ≤ k := by
  have sep (i) (hi : i ∈ S) (j) (hj : j ∈ S) (lt : i < j)
      (eq : t.color (u i) = t.color (u j)) : False := by
    have same := h.outside _ (inside i hi) _ (inside j hj) eq
    rcases ordered i hi j hj lt with no | no
    · exact no ((same _ (outside i hi)).1.mp (adj i hi))
    · exact no ((same _ (outside j hj)).1.mpr (adj j hj))
  have inj : Set.InjOn (fun i => t.color (u i)) ↑S := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt | e | gt
    · exact (sep i hi j hj lt eq).elim
    · exact e
    · exact (sep j hj i hi gt eq.symm).elim
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem six_classes (h : t.Context d G) (S : Finset ℕ) (part : Fin 6 → Finset ℕ)
    (u v : Fin 6 → ℕ → V) (cover : ∀ i ∈ S, ∃ a, i ∈ part a)
    (inside : ∀ a, ∀ i ∈ part a, u a i ∈ t.verts)
    (outside : ∀ a, ∀ i ∈ part a, v a i ∉ t.verts)
    (adj : ∀ a, ∀ i ∈ part a, G (u a i) (v a i))
    (ordered : ∀ a, ∀ i ∈ part a, ∀ j ∈ part a, i < j →
      ¬ G (u a j) (v a i) ∨ ¬ G (u a i) (v a j)) :
    S.card ≤ 6*k := by
  have sub : S ⊆ univ.biUnion part := by
    intro i hi
    obtain ⟨a,ha⟩ := cover i hi
    exact mem_biUnion.mpr ⟨a,mem_univ _,ha⟩
  calc
    S.card ≤ (univ.biUnion part).card := card_le_card sub
    _ ≤ ∑ a, (part a).card := card_biUnion_le
    _ ≤ ∑ _ : Fin 6, k := sum_le_sum fun a _ =>
      split_bound h _ (u a) (v a) (inside a) (outside a) (adj a) (ordered a)
    _ = 6*k := by simp

/-- Outside tests distinguish roles even if the selected vertices
have no edges to each other. -/
theorem distinct (h : t.Context d G) (A : Finset V) (sub : A ⊆ t.verts)
    (tests : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z ∉ t.verts, G x z ∧ ¬ G y z) :
    (A.image t.color).card = A.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  by_contra ne
  obtain ⟨z,hz,yes,no⟩ := tests x hx y hy ne
  exact no ((h.outside _ (sub hx) _ (sub hy) eq z hz).1.mp yes)

theorem overlap {α : Type} [DecidableEq α] [Fintype α]
    (A B : Finset α) (large : Fintype.card α < A.card+B.card) :
    ∃ c ∈ A, c ∈ B := by
  by_contra no
  have sep : Disjoint A B := disjoint_left.mpr fun c ha hb => no ⟨c,ha,hb⟩
  have le := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint sep] at le
  exact (not_le.mpr large) le

theorem guard (h : t.Context d G) (A B : Finset V)
    (anchors : (A.image t.color).card = 138)
    (guards : B.card = 14) (small : k ≤ 151) (sub : B ⊆ t.verts)
    (tests : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ z ∉ t.verts, G x z ∧ ¬ G y z) :
    ∃ x ∈ B, ∃ y ∈ A, t.color x = t.color y := by
  have size := distinct h B sub tests
  obtain ⟨c,hb,ha⟩ := overlap (B.image t.color) (A.image t.color)
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨x,hx,ex⟩ := mem_image.mp hb
  obtain ⟨y,hy,ey⟩ := mem_image.mp ha
  exact ⟨x,hx,y,hy,ex.trans ey.symm⟩

end HasseJump.Clique.Bipartite
