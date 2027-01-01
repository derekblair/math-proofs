import MathProofs.HasseJump.BagSelectPrefix

/-! # Preserve a hereditary condition while refining bags

Work below the original co-occurrence relation. Membership in that
relation matters even after the maximal candidate has been chosen.
The empty candidate need not have a host node in an empty forest.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset Exact.Completion

variable {n k : ℕ} {G : Fin n → Fin n → Bool}
  {H R : Fin n → Fin n → Prop} {P : Area n → Prop} {A : Area n}

theorem within_bag (T : Decomposition R k) (down : Hereditary P) (empty : P ∅)
    (kept : ∀ i, P (T.bag i)) (inside : ∀ x y, H x y → Profile.together T x y)
    (cl : CliqueOn H A) : P A := by
  rcases A.eq_empty_or_nonempty with eq | ne
  · exact eq.symm ▸ empty
  have near : CliqueOn (Profile.together T) A :=
    fun x mx y my => inside x y (cl x mx y my)
  obtain ⟨i,sub⟩ := Profile.clique_bag T near ne
  exact down sub (kept i)

theorem maximal_kept (sym : ∀ x y, G x y = G y x) (e : Envelope G k H)
    (st : Stable G H) (keep : ∀ B, CliqueOn H B → P B) (cl : CliqueOn H A) :
    ∃ B, Candidate G univ B ∧ B.card ≤ k+1 ∧ P B ∧ A ⊆ B := by
  classical
  let pool := (univ : Area n).powerset.filter fun B => A ⊆ B ∧ CliqueOn H B
  have start : A ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Subset.rfl,cl⟩
  obtain ⟨B,member,top⟩ := exists_max_image pool Finset.card ⟨A,start⟩
  obtain ⟨_,sub,clique⟩ := mem_filter.mp member
  refine ⟨B,⟨subset_univ _,fun x mx y my ne => st.pair sym clique mx my ne,?_⟩,
    e.small clique,keep B clique,sub⟩
  intro v mv full
  have root : v ∈ sideOf G univ B v := mem_sideOf.mpr ⟨mv,.inl rfl⟩
  have touch : ∀ b ∈ B, ∃ z ∈ sideOf G univ B v, H z b := by
    intro b mb
    obtain ⟨z,mz,edge⟩ := Patch.last_contact mv (subset_univ _) full b mb
    exact ⟨z,mz,e.contains z b (induced_iff.mp edge).2.2⟩
  obtain ⟨z,mz,big⟩ := e.pivot (e.connected_side sym mv) ⟨v,root⟩ clique touch
  have out := (mem_sdiff.mp (mem_sideOf.mp mz).1).2
  have le := top (insert z B) (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),sub.trans (subset_insert _ _),big⟩)
  rw [card_insert_of_notMem out] at le
  omega

end HasseJump.Frontier.Detour.Select
