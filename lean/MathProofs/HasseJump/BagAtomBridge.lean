import MathProofs.HasseJump.BagAtomContact

/-! # Extending a boundary inside a single bag

The chosen vertex of the component need not be its highest vertex.
This lets the search use different sides of a separator without
changing the forest witness.
-/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Finset

variable {P : Poset} [DecidableRel (HasseAdj P.code.rel)]
  {r : Fin P.code.N → Fin P.code.N → Bool} {k : ℕ}
  {T E D : Finset (Fin P.code.N)}

private theorem reach_bag (h : Frontier.Valid (HasseAdj P.code.rel) r k)
    (con : ConnectedSet (HasseAdj P.code.rel) T)
    {b t : Fin P.code.N} (mt : t ∈ T) (bt : r b t)
    {a : Fin P.code.N} (ma : a ∈ T) (edge : HasseAdj P.code.rel a b) :
    ∃ z ∈ T, z ∈ bag (HasseAdj P.code.rel) r b := by
  by_contra no
  have start : r a b := (h.2.2.2.2.1 _ _ edge).resolve_right fun ba =>
    no ⟨a,ma,(Frontier.mem _ _ _ _).mpr ⟨ba,.inr ⟨b,h.1 b,.inr edge⟩⟩⟩
  have tb : r t b := by
    refine con (fun x => r x b) ⟨a,ma,start⟩ ?_ t mt
    intro x _ y my xb e
    rcases h.2.2.2.2.1 x y (e.elim id Or.symm) with xy | yx
    · exact (h.2.2.2.1 x b y xb xy).resolve_left fun by' =>
        no ⟨y,my,(Frontier.mem _ _ _ _).mpr ⟨by',.inr ⟨x,xb,e⟩⟩⟩
    exact h.2.1 y x b yx xb
  exact no ⟨t,mt,(Frontier.mem _ _ _ _).mpr ⟨bt,.inl (h.2.2.1 b t bt tb)⟩⟩

theorem extend_bag (h : Frontier.Valid (HasseAdj P.code.rel) r k)
    (con : ConnectedSet (HasseAdj P.code.rel) T) (ne : T.Nonempty)
    (touch : Touches P T E) {p : Fin P.code.N} (old : E ⊆ bag (HasseAdj P.code.rel) r p) :
    ∃ z ∈ T, ∃ u, insert z E ⊆ bag (HasseAdj P.code.rel) r u := by
  obtain ⟨t,mt,top⟩ := top_connected _ r h con ne
  have up (a) (ma : a ∈ T) : r a t := (mem_filter.mp (top ma)).2
  have cmp (b) (mb : b ∈ E) : r b t ∨ r t b := by
    obtain ⟨a,ma,e⟩ := touch b mb
    rcases h.2.2.2.2.1 _ _ e with ab | ba
    · exact h.2.2.2.1 a b t ab (up a ma)
    exact .inl (h.2.1 b a t ba (up a ma))
  by_cases high : ∀ b ∈ E, r t b
  · refine ⟨t,mt,t,insert_subset ((Frontier.mem _ _ _ _).mpr ⟨h.1 _,.inl rfl⟩) ?_⟩
    intro b mb
    obtain ⟨a,ma,e⟩ := touch b mb
    exact (Frontier.mem _ _ _ _).mpr ⟨high b mb,.inr ⟨a,up a ma,.inl e⟩⟩
  push Not at high
  obtain ⟨b,mb,nb⟩ := high
  obtain ⟨u,mu,lo⟩ := exists_min_image E (fun v => (below r v).card) ⟨b,mb⟩
  have pu := ((Frontier.mem _ _ _ _).mp (old mu)).1
  have least (v) (mv : v ∈ E) : r u v := by
    by_cases eq : u = v
    · exact eq ▸ h.1 u
    have pv := ((Frontier.mem _ _ _ _).mp (old mv)).1
    exact (h.2.2.2.1 p u v pu pv).resolve_right fun vu =>
      (lo v mv).not_gt (below_strict _ r h vu (Ne.symm eq))
  have ut := h.2.1 u b t (least b mb) ((cmp b mb).resolve_right nb)
  obtain ⟨a,ma,au⟩ := touch u mu
  obtain ⟨z,mz,here⟩ := reach_bag h con mt ut ma au
  exact ⟨z,mz,u,insert_subset here fun v mv =>
    propagate _ r k h pu (least v mv) (old mv)⟩

theorem bridge (h : Frontier.Valid (HasseAdj P.code.rel) r k)
    (con : ConnectedSet (HasseAdj P.code.rel) D) (ne : D.Nonempty)
    (dis : Disjoint D E) (area : Together P E) (touch : Touches P D E)
    (old : E = ∅ ∨ ∃ p, E ⊆ bag (HasseAdj P.code.rel) r p) :
    ∃ z ∈ D, Together P (insert z E) ∧ ∃ u, insert z E ⊆ bag (HasseAdj P.code.rel) r u := by
  obtain ⟨T,sub,nt,ct,ht,inside⟩ := local_contact con ne dis area touch
  have seed : ∃ p, E ⊆ bag (HasseAdj P.code.rel) r p := by
    rcases old with eq | ok
    · obtain ⟨p,_⟩ := ne
      exact ⟨p,eq.symm ▸ empty_subset _⟩
    exact ok
  obtain ⟨p,mp⟩ := seed
  obtain ⟨z,mz,hit⟩ := extend_bag h ct nt ht mp
  exact ⟨z,sub mz,inside z mz,hit⟩

end HasseJump.Frontier.Exact.Atoms
