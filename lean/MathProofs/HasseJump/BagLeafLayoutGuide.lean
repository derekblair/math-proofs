import MathProofs.HasseJump.BagLeafLayoutResult

/-! # Recovering a guide for a terminal piece

The split graph still uses the whole vertex type. Give every retired
name its own block with empty crossing cover. This also handles an
empty graph or an empty bag budget. The layout then supplies exactly
the promise required by the executable guide search.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Guide Select Improve

variable {n a k m t : ℕ} {G H : Fin n → Fin n → Bool} {U T : Area n}
  {L : Finset (Area n)} {g : GuideTree n}

theorem add_isolates (layout : Layout (induced H U) t L U)
    (size : ∀ C ∈ L, C.card ≤ m) (sub : T ⊆ univ \ U) :
    ∃ M, Layout (induced H U) t M (U ∪ T) ∧ ∀ C ∈ M, C.card ≤ max 1 m := by
  induction T using Finset.induction_on with
  | empty =>
    rw [union_empty]
    exact ⟨L,layout,fun C mc => (size C mc).trans (le_max_right _ _)⟩
  | @insert x T _ ih =>
    obtain ⟨M,h,s⟩ := ih ((subset_insert _ _).trans sub)
    have off := (mem_sdiff.mp (sub (mem_insert_self x T))).2
    have left : Thin (induced H U) t {x} := by
      refine ⟨∅,?_,by simp⟩
      intro i mi j _ e
      exact (off ((mem_singleton.mp mi) ▸ (induced_iff.mp e).1)).elim
    have right : Thin (induced H U) t (U ∪ T) :=
      ⟨∅,fun _ _ _ miss e => (miss (mem_union_left _ (induced_iff.mp e).2.1)).elim,by simp⟩
    rw [union_insert,← singleton_union]
    refine ⟨insert {x} M,.fork left right (.leaf (mem_insert_self _ _))
      (Layout.mono h (subset_insert _ _)),?_⟩
    intro C mc
    rcases mem_insert.mp mc with rfl | old
    · rw [card_singleton]
      exact le_max_left _ _
    exact s C old

theorem Piece.screened_guide (p : Piece (improve G k) H U) (stop : Exhausted H U)
    (sym : ∀ i j, G i j = G j i)
    (low : a ≤ k) (link : g.Linked) (all : g.names = univ)
    (sizes : ∀ B ∈ g.bags, B.card ≤ m) (h : Screened G (improve G k) a g) :
    ∃ d, Guide.guide (induced H U) (3*a) (max 1 m) = some d ∧
      d.Usable (induced H U) (3*a) (max 1 m) ∧ d.names = univ := by
  obtain ⟨_,layout,size⟩ := p.screened_layout stop sym low link all sizes h
  obtain ⟨M,whole,bound⟩ := add_isolates layout size (T := univ \ U) subset_rfl
  rw [union_sdiff_of_subset (subset_univ _)] at whole
  have symH := (p.project (improve_sym sym)).1
  have ok := guide_spec (t := 3*a) (induced_sym (U := U) symH) (p := max 1 m) (by omega)
  cases answer : Guide.guide (induced H U) (3*a) (max 1 m) with
  | none =>
    rw [answer] at ok
    exact (ok M whole bound).elim
  | some d =>
    rw [answer] at ok
    exact ⟨d,rfl,ok⟩

theorem Piece.guide (p : Piece (improve G k) H U) (stop : Exhausted H U)
    (sym : ∀ i j, G i j = G j i) (w : TreewidthLE (fun i j => G i j = true) k)
    (low : a ≤ k) (link : g.Linked) (all : g.names = univ) (edges : g.Covers G)
    (sizes : ∀ B ∈ g.bags, B.card ≤ m) (h : Admissible G k a g) :
    ∃ d, Guide.guide (induced H U) (3*a) (max 1 m) = some d ∧
      d.Usable (induced H U) (3*a) (max 1 m) ∧ d.names = univ := by
  have inside : g.Inside G ∅ :=
    fun x mx y e => edges x (mem_sdiff.mp mx).1 y (by rw [all]; exact mem_univ _) e
  exact p.screened_guide stop sym low link all sizes
    (h.screened sym w link (P := ∅) (by simp) inside)

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
