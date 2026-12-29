import MathProofs.HasseJump.ExpressionExteriorTrack

/-! # Cross edges with different vertex colourings

Both substitute children must pass the same future test. For a cross
pair change one endpoint at a time, using the exterior row of the
corresponding child. The original union has no cross edges of its own.
-/

namespace HasseJump.Clique.Search.Exterior
open Term Finset Cuts

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
  {G : V → V → Prop} [DecidableRel G] {d : Bool} {f : Future K}
  {l r a b : Term V K}

private theorem cross (h : Fits d G f (fork l r)) (sl : Tracks G l a) (sr : Tracks G r b)
    {x y : V} (hx : x ∈ a.verts) (hy : y ∈ b.verts) :
    (G x y ↔ f (a.color x,b.color y) = true) ∧
    (G y x ↔ f (b.color y,a.color x) = true) := by
  obtain ⟨u,hu,c,e⟩ := sl.witness x hx
  obtain ⟨v,hv,g,z⟩ := sr.witness y hy
  have ny : y ∉ l.verts := fun m => h.valid.2.2 y m (by rwa [← sr.support])
  have nv : v ∉ l.verts := fun m => h.valid.2.2 v m hv
  have nu := h.valid.2.2 u hu
  have left := (same G).mp e y ny
  have right := (same G).mp z u nu
  have mu : u ∈ (fork l r).verts := mem_union_left _ hu
  have mv : v ∈ (fork l r).verts := mem_union_right _ hv
  rw [c,g,left.1,left.2,right.2,right.1]
  constructor
  · simpa [color,edge,hu,nv,nu] using h.arcs u mu v mv
  · simpa [color,edge,hu,nv,nu] using h.arcs v mv u mu

theorem replace_pair (h : Fits d G f (fork l r)) (sl : Tracks G l a) (sr : Tracks G r b)
    (ha : Fits d G f a) (hb : Fits d G f b) : Fits d G f (fork a b) := by
  have sep : ∀ x ∈ a.verts, x ∉ b.verts := by
    rw [sl.support,sr.support]
    exact h.valid.2.2
  have rev : ∀ x ∈ b.verts, x ∉ a.verts := fun x hx m => sep x m hx
  refine ⟨⟨ha.valid,hb.valid,sep⟩,?_⟩
  intro x hx y hy
  rcases mem_union.mp hx with p | p <;> rcases mem_union.mp hy with q | q
  · simpa [color,edge,p,q,sep x p] using ha.arcs x p y q
  · simpa [color,edge,p,rev y q,sep x p] using (cross h sl sr p q).1
  · simpa [color,edge,rev x p,q,sep y q] using (cross h sl sr q p).2
  · simpa [color,edge,p,q,rev x p,rev y q] using hb.arcs x p y q

end HasseJump.Clique.Search.Exterior
