import MathProofs.HasseJump.BagDetourEnvelope

/-! # Extending a clique to a candidate

Stability keeps two clique vertices linked after removing the other
members of the clique. A full component outside a maximal clique
would give a pivot enlarging it.
-/

namespace HasseJump.Frontier.Detour
open Finset Exact.Completion

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {H : Fin n → Fin n → Prop}
  {B S : Area n} {x y v : Fin n}

private theorem side_step (mx : x ∈ sideOf G univ S v)
    (my : y ∈ univ \ S) (edge : G x y = true) : y ∈ sideOf G univ S v := by
  obtain ⟨inside,eq | path⟩ := mem_sideOf.mp mx
  · subst x
    exact mem_sideOf.mpr ⟨my,.inr (.edge edge)⟩
  exact mem_sideOf.mpr ⟨my,.inr (path.trans (.edge edge) inside)⟩

theorem Stable.pair (st : Stable G H) (sym : ∀ a b, G a b = G b a)
    (cl : CliqueOn H B) (mx : x ∈ B) (my : y ∈ B) (ne : x ≠ y) :
    Link G (univ \ B) x y := by
  let D := (B.erase x).erase y
  have nx : x ∉ D := fun m => (mem_erase.mp (mem_of_mem_erase m)).1 rfl
  have ny : y ∉ D := notMem_erase _ _
  have sub : D ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have clique : CliqueOn H D := fun a ma b mb => cl a (sub ma) b (sub mb)
  let f := fun z => decide (z ∈ sideOf G univ D x)
  have rigid : Rigid (fun a b => G a b = true) D f := by
    intro a b edge na nb
    apply Bool.eq_iff_iff.mpr
    simp only [f,decide_eq_true_eq]
    exact ⟨fun ha => side_step ha (mem_sdiff.mpr ⟨mem_univ _,nb⟩) edge,
      fun hb => side_step hb (mem_sdiff.mpr ⟨mem_univ _,na⟩) ((sym b a).trans edge)⟩
  have same := st D f clique rigid x y (cl x mx y my) nx ny
  have here : x ∈ sideOf G univ D x :=
    mem_sideOf.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,nx⟩,.inl rfl⟩
  have there : y ∈ sideOf G univ D x :=
    of_decide_eq_true (same.symm.trans (decide_eq_true here))
  have rest : univ \ D ⊆ insert x (insert y (univ \ B)) := by
    intro a ma
    by_cases ax : a = x
    · exact mem_insert.mpr (.inl ax)
    by_cases ay : a = y
    · exact mem_insert_of_mem (mem_insert.mpr (.inl ay))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_univ _,fun h => (mem_sdiff.mp ma).2 (mem_erase.mpr
        ⟨ay,mem_erase.mpr ⟨ax,h⟩⟩)⟩))
  have path := (mem_sideOf.mp there).2.resolve_left (Ne.symm ne)
  have q : Link G (insert y (univ \ B)) x y :=
    (path.mono rest).insert_cases.elim id And.right
  exact q.insert_cases.elim id And.left

/-- Propagate a closed predicate right up to the final edge. The
endpoint itself need not belong to the allowed interior. -/
private theorem approach {P : Fin n → Prop} (p : Link G S x y) (start : P x)
    (next : ∀ a, P a → ∀ b ∈ S, G a b = true → P b) :
    ∃ z, P z ∧ G z y = true := by
  obtain ⟨l,route,inside⟩ := p
  induction route with
  | edge edge => exact ⟨_,start,edge⟩
  | step edge _ ih =>
    obtain ⟨mz,tail⟩ := List.forall_mem_cons.mp inside
    exact ih (next _ start _ mz edge) tail

theorem Envelope.connected_side (e : Envelope G k H) (sym : ∀ a b, G a b = G b a)
    (mv : v ∈ univ \ B) : ConnectedSet H (sideOf G univ B v) := by
  let C := sideOf G univ B v
  have root : v ∈ C := mem_sideOf.mpr ⟨mv,.inl rfl⟩
  intro P seed closed
  have carry (a b) (ma : a ∈ C) (mb : b ∈ C) (pa : P a)
      (p : Link G (univ \ B) a b) : P b := by
    have next : ∀ u, u ∈ C ∧ P u → ∀ z ∈ univ \ B, G u z = true → z ∈ C ∧ P z := by
      intro u h z mz edge
      have member := side_step h.1 mz edge
      exact ⟨member,closed u h.1 z member h.2 (.inl (e.contains u z edge))⟩
    obtain ⟨u,hu,edge⟩ := approach (P := fun z => z ∈ C ∧ P z) p ⟨ma,pa⟩ next
    exact (next u hu b (mem_sideOf.mp mb).1 edge).2
  obtain ⟨a,ma,pa⟩ := seed
  have pv : P v := by
    rcases (mem_sideOf.mp ma).2 with eq | path
    · exact eq ▸ pa
    exact carry a v ma root pa (path.flip sym)
  intro b mb
  rcases (mem_sideOf.mp mb).2 with eq | path
  · exact eq.symm ▸ pv
  exact carry v b root mb pv path

theorem Envelope.extend (e : Envelope G k H) (sym : ∀ x y, G x y = G y x)
    (st : Stable G H) {A : Area n} (cl : CliqueOn H A) :
    ∃ B, Candidate G univ B ∧ B.card ≤ k+1 ∧ A ⊆ B := by
  classical
  let family := (univ : Area n).powerset.filter fun B => A ⊆ B ∧ CliqueOn H B
  have start : A ∈ family :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Subset.rfl,cl⟩
  obtain ⟨B,mem,maximal⟩ := exists_max_image family Finset.card ⟨A,start⟩
  obtain ⟨_,sub,clique⟩ := mem_filter.mp mem
  refine ⟨B,⟨subset_univ _,fun x mx y my ne => st.pair sym clique mx my ne,?_⟩,
    e.small clique,sub⟩
  intro v mv full
  let C := sideOf G univ B v
  have root : v ∈ C := mem_sideOf.mpr ⟨mv,.inl rfl⟩
  have touch : ∀ b ∈ B, ∃ z ∈ C, H z b := by
    intro b mb
    obtain ⟨z,mz,edge⟩ := approach (P := fun z => z ∈ C) (full b mb) root
      (fun _ hu _ mw edge => side_step hu mw edge)
    exact ⟨z,mz,e.contains z b edge⟩
  obtain ⟨z,mz,big⟩ := e.pivot (e.connected_side sym mv) ⟨v,root⟩ clique touch
  have outside := (mem_sdiff.mp (mem_sideOf.mp mz).1).2
  have le := maximal (insert z B) (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),sub.trans (subset_insert _ _),big⟩)
  rw [card_insert_of_notMem outside] at le
  omega

end HasseJump.Frontier.Detour
