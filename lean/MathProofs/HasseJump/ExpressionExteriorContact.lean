import MathProofs.HasseJump.ExpressionExteriorExact

/-! # A necessary condition on every successful guide

Descend to a minimal subterm containing the ends of a target edge.
It must be a fork and has no current edges. Equal colours there imply
identical rows and columns on the entire target, including the inside.
-/

namespace HasseJump.Clique.Search.Exterior
open Term Finset

variable {V : Type} [DecidableEq V] {G : V → V → Prop} {D : Finset V → Prop}
  {d : Bool} {k : ℕ} {t : Term V (Fin k)}

def Reduced (G : V → V → Prop) :=
  ∀ x y, (∀ z, (G x z ↔ G y z) ∧ (G z x ↔ G z y)) → x = y

def Contact (G : V → V → Prop) (S : Finset V) := ∃ x ∈ S, ∃ y ∈ S, G x y

private theorem no_arc (h : t.Context d G) (no : ¬ Contact G t.verts)
    (x) (hx : x ∈ t.verts) (y) (hy : y ∈ t.verts) : ¬ t.edge d x y := by
  obtain ⟨f,ok⟩ := h.inside
  exact fun e => no ⟨x,hx,y,hy,(ok x hx y hy).mpr (.inl e)⟩

theorem singletons (red : Reduced G) (h : t.Context d G)
    (blank : ∀ x ∈ t.verts, ∀ y ∈ t.verts, ¬ t.edge d x y) :
    t.verts.card ≤ k := by
  obtain ⟨f,ok⟩ := h.inside
  have inj : Set.InjOn t.color ↑t.verts := by
    intro x hx y hy eq
    apply red x y
    intro z
    by_cases hz : z ∈ t.verts
    · rw [ok x hx z hz,ok y hy z hz,ok z hz x hx,ok z hz y hy,
        or_iff_right (blank x hx z hz),or_iff_right (blank y hy z hz),
        or_iff_right (blank z hz x hx),or_iff_right (blank z hz y hy),eq]
      exact ⟨Iff.rfl,Iff.rfl⟩
    · exact h.outside x hx y hy eq z hz
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem first_contact (irr : ∀ x, ¬ G x x) (red : Reduced G)
    (h : t.Context d G) (g : Guided D t) (hit : Contact G t.verts) :
    ∃ S, D S ∧ Contact G S ∧ S.card ≤ k := by
  induction t with
  | empty i => simp [Contact,verts] at hit
  | leaf x i => simp [Contact,verts,irr] at hit
  | paint i j t ih => exact ih h.paint g hit
  | link i j t ih => exact ih h.link g hit
  | fork l r il ir =>
    by_cases a : Contact G l.verts
    · exact il h.left g.2.1 a
    by_cases b : Contact G r.verts
    · exact ir h.right g.2.2 b
    refine ⟨_,g.root,hit,singletons red h ?_⟩
    rintro x _ y _ (⟨hx,hy,e⟩ | ⟨hx,hy,e⟩)
    · exact no_arc h.left a x hx y hy e
    · exact no_arc h.right b x hx y hy e

end HasseJump.Clique.Search.Exterior
