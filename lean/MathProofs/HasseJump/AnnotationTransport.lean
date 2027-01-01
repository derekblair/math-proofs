import MathProofs.HasseJump.AnnotationRealized

/-! # Naming the vertices of a verifier graph

A bijection preserving colours and both relations preserves the entire
state. In particular the final acceptance test can be read on the named
vertices, with no enumeration of the anonymous positions.
-/

namespace HasseJump.Clique.Verifier

private def NameInvariant {F : Type → Type} (a : Transitions F) : Prop :=
  ∀ {X V K : Type} (g : Graph X K) (h : Graph V K) (e : X ≃ V),
    (∀ x, g.color x = h.color (e x)) →
    (∀ b x y, g.edge b x y ↔ h.edge b (e x) (e y)) →
    a.view g = a.view h

private theorem tests_invariant : NameInvariant tests := by
  intro X V K g h e colors edges
  change base g = base h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    apply propext
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨e x,Eq.mp (congrArg p (colors x)) hx⟩
    · rintro ⟨v,hv⟩
      obtain ⟨x,rfl⟩ := e.surjective v
      exact ⟨x,Eq.mpr (congrArg p (colors x)) hv⟩
  · funext p
    apply propext
    constructor
    · rintro ⟨x,y,ne,hx,hy⟩
      exact ⟨e x,e y,fun eq => ne (e.injective eq),
        Eq.mp (congrArg p (colors x)) hx,Eq.mp (congrArg p (colors y)) hy⟩
    · rintro ⟨u,v,ne,hu,hv⟩
      obtain ⟨x,rfl⟩ := e.surjective u
      obtain ⟨y,rfl⟩ := e.surjective v
      exact ⟨x,y,fun eq => ne (congrArg e eq),
        Eq.mpr (congrArg p (colors x)) hu,Eq.mpr (congrArg p (colors y)) hv⟩
  · funext b p q
    apply propext
    constructor
    · rintro ⟨x,y,edge,hx,hy⟩
      exact ⟨e x,e y,(edges b x y).mp edge,
        Eq.mp (congrArg p (colors x)) hx,Eq.mp (congrArg q (colors y)) hy⟩
    · rintro ⟨u,v,edge,hu,hv⟩
      obtain ⟨x,rfl⟩ := e.surjective u
      obtain ⟨y,rfl⟩ := e.surjective v
      exact ⟨x,y,(edges b x y).mpr edge,
        Eq.mpr (congrArg p (colors x)) hu,Eq.mpr (congrArg q (colors y)) hv⟩

private theorem layer_invariant {F : Type → Type} (a : Transitions F)
    (ih : NameInvariant a) : NameInvariant a.layer := by
  intro X V K g h e colors edges
  change extensions a g = extensions a h
  refine Prod.ext (tests_invariant g h e colors edges) ?_
  apply Set.ext
  intro u
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨fun y => p (e.symm y),?_⟩
    exact (ih (g.mark p) (h.mark (fun y => p (e.symm y))) e
      (fun x => Prod.ext (colors x) (congrArg p (e.symm_apply_apply x).symm)) edges).symm
  · rintro ⟨p,rfl⟩
    exact ⟨fun x => p (e x),ih (g.mark (fun x => p (e x))) (h.mark p) e
      (fun x => Prod.ext (colors x) rfl) edges⟩

theorem view_equiv {X V K : Type} (g : Graph X K) (h : Graph V K) (e : X ≃ V)
    (colors : ∀ x, g.color x = h.color (e x))
    (edges : ∀ b x y, g.edge b x y ↔ h.edge b (e x) (e y)) :
    machine.view g = machine.view h := by
  have inv : NameInvariant machine :=
    layer_invariant _ (layer_invariant _ (layer_invariant _ (layer_invariant tests tests_invariant)))
  exact inv g h e colors edges

theorem accept_named {V X K : Type} [Fintype V] {lt : V → V → Prop} [DecidableRel lt]
    [IsStrictOrder V lt] (g : Graph X K) (f : X → V) (bij : Function.Bijective f)
    {D : V → V → Prop} {S : V → V → Bool}
    (arcs : ∀ x y, g.edge false x y ↔ D (f x) (f y))
    (sel : ∀ x y, g.edge true x y ↔ S (f x) (f y) = true)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) :
    Accept (machine.view g) ↔ Feasible (coversB lt) S := by
  let e := Equiv.ofBijective f bij
  let h : Graph V K := ⟨fun v => g.color (e.symm v),
    fun b u v => if b then S u v = true else D u v⟩
  have colors (x : X) : g.color x = h.color (e x) :=
    congrArg g.color (e.symm_apply_apply x).symm
  have edges (b : Bool) (x y : X) : g.edge b x y ↔ h.edge b (e x) (e y) := by
    cases b with
    | false => exact arcs x y
    | true => exact sel x y
  rw [view_equiv g h e colors edges]
  exact accept_iff (lt := lt) h (S := S) (fun _ _ => Iff.rfl) reach

end HasseJump.Clique.Verifier
