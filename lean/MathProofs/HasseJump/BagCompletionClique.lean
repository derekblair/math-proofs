import MathProofs.HasseJump.BagCompletion

/-! # Reading the next boundary from a completed graph

The certificate order is used only here, to prove that a scan for
a common neighbour of the exterior clique will succeed.
-/

namespace HasseJump.Frontier.Exact.Completion
open Finset

variable {V : Type} {H : V → V → Prop} {k : ℕ} {B D : Finset V}

def CliqueOn (H : V → V → Prop) (B : Finset V) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, H x y

variable [Fintype V] [DecidableEq V] [DecidableRel H] {r : V → V → Bool}

theorem lowest (h : Valid H r k) (cl : CliqueOn H B) (ne : B.Nonempty) :
    ∃ u ∈ B, B ⊆ bag H r u := by
  obtain ⟨u,mu,lo⟩ := exists_min_image B (fun x => (below r x).card) ne
  refine ⟨u,mu,fun v mv => ?_⟩
  have e := cl u mu v mv
  have up : r u v := by
    by_cases same : u = v
    · subst v
      exact h.1 u
    exact (h.2.2.2.2.1 u v e).resolve_right fun vu =>
      (lo v mv).not_gt (below_strict H r h vu (Ne.symm same))
  exact (Frontier.mem _ _ _ _).mpr ⟨up,.inr ⟨u,h.1 u,.inl e⟩⟩

theorem clique_size (h : Valid H r k) (cl : CliqueOn H B) : B.card ≤ k+1 := by
  rcases B.eq_empty_or_nonempty with eq | ne
  · rw [eq,card_empty]
    exact Nat.zero_le _
  obtain ⟨u,_,sub⟩ := lowest h cl ne
  exact (card_le_card sub).trans (h.2.2.2.2.2 u)

private theorem meets (h : Valid H r k) (con : ConnectedSet H D)
    {a t u : V} (ma : a ∈ D) (mt : t ∈ D) (ut : r u t) (e : H a u) :
    ∃ z ∈ D, z ∈ bag H r u := by
  by_contra no
  have au : r a u := (h.2.2.2.2.1 _ _ e).resolve_right fun ua =>
    no ⟨a,ma,(Frontier.mem _ _ _ _).mpr ⟨ua,.inr ⟨u,h.1 u,.inr e⟩⟩⟩
  have tu : r t u := by
    refine con (fun x => r x u) ⟨a,ma,au⟩ ?_ t mt
    intro x _ y my xu edge
    have cmp : r x y ∨ r y x :=
      edge.elim (h.2.2.2.2.1 _ _) (fun f => (h.2.2.2.2.1 _ _ f).symm)
    rcases cmp with xy | yx
    · exact (h.2.2.2.1 x u y xu xy).resolve_left fun uy =>
        no ⟨y,my,(Frontier.mem _ _ _ _).mpr ⟨uy,.inr ⟨x,xu,edge⟩⟩⟩
    exact h.2.1 _ _ _ yx xu
  exact no ⟨t,mt,(Frontier.mem _ _ _ _).mpr ⟨ut,.inl (h.2.2.1 _ _ ut tu)⟩⟩

theorem entrance (h : Valid H r k) (closed : Sealed H k)
    (con : ConnectedSet H D) (ne : D.Nonempty) (cl : CliqueOn H B)
    (touch : ∀ b ∈ B, ∃ x ∈ D, H x b) :
    ∃ z ∈ D, CliqueOn H (insert z B) := by
  have extend (z : V) (mz : z ∈ D) (u : V) (hit : insert z B ⊆ bag H r u) :
      ∃ z ∈ D, CliqueOn H (insert z B) := by
    obtain ⟨T,f,_,eq,_⟩ := sound H r k h
    have sub : insert z B ⊆ T.bag (f u) := by rw [eq]; exact hit
    exact ⟨z,mz,fun _ a _ b => closed.adj T (sub a) (sub b)⟩
  obtain ⟨t,mt,top⟩ := top_connected H r h con ne
  have up (a) (ma : a ∈ D) : r a t := (mem_filter.mp (top ma)).2
  by_cases high : ∀ b ∈ B, r t b
  · refine extend t mt t (insert_subset ((Frontier.mem _ _ _ _).mpr ⟨h.1 _,.inl rfl⟩) ?_)
    intro b mb
    obtain ⟨a,ma,e⟩ := touch b mb
    exact (Frontier.mem _ _ _ _).mpr ⟨high b mb,.inr ⟨a,up a ma,.inl e⟩⟩
  push Not at high
  obtain ⟨b,mb,low⟩ := high
  obtain ⟨a,ma,e⟩ := touch b mb
  have bt : r b t := by
    rcases h.2.2.2.2.1 _ _ e with ab | ba
    · exact (h.2.2.2.1 a t b (up a ma) ab).resolve_left low
    exact h.2.1 _ _ _ ba (up a ma)
  obtain ⟨u,mu,sub⟩ := lowest h cl ⟨b,mb⟩
  have ut := h.2.1 u b t ((Frontier.mem _ _ _ _).mp (sub mb)).1 bt
  obtain ⟨v,mv,vu⟩ := touch u mu
  obtain ⟨z,mz,here⟩ := meets h con mv mt ut vu
  exact extend z mz u (insert_subset here sub)

end HasseJump.Frontier.Exact.Completion
