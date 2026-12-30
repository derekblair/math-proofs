import MathProofs.HasseJump.ExpressionCutPlan
import MathProofs.HasseJump.ExpressionFuture

/-! # Substitution without preserving the colour at each vertex

A new vertex of colour i needs an old vertex of colour i with the same
exterior row. Several new vertices may use one old vertex. At a union
the rows are restricted to the smaller exterior of the parent.
-/

namespace HasseJump.Clique.Search.Exterior
open Term Finset
open HasseJump.Clique.Search.Cuts (row)

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
  {G : V → V → Prop} [DecidableRel G] {l r a b t u v : Term V K}

structure Tracks (G : V → V → Prop) [DecidableRel G] (t u : Term V K) : Prop where
  support : u.verts = t.verts
  witness : ∀ x ∈ u.verts, ∃ y ∈ t.verts, u.color x = t.color y ∧
    row G t.verts x = row G t.verts y

theorem Tracks.refl (t : Term V K) : Tracks G t t :=
  ⟨rfl,fun x hx => ⟨x,hx,rfl,rfl⟩⟩

theorem Tracks.trans (s : Tracks G t u) (q : Tracks G u v) : Tracks G t v := by
  refine ⟨q.support.trans s.support,?_⟩
  intro x hx
  obtain ⟨y,hy,c,h⟩ := q.witness x hx
  obtain ⟨z,hz,e,f⟩ := s.witness y hy
  rw [s.support] at h
  exact ⟨z,hz,c.trans e,h.trans f⟩

theorem Tracks.paint (s : Tracks G t u) (i j : K) :
    Tracks G (.paint i j t) (.paint i j u) := by
  refine ⟨s.support,?_⟩
  intro x hx
  obtain ⟨y,hy,c,h⟩ := s.witness x hx
  exact ⟨y,hy,congrArg (recode i j) c,h⟩

theorem Tracks.link (s : Tracks G t u) (i j : K) :
    Tracks G (.link i j t) (.link i j u) := ⟨s.support,s.witness⟩

theorem Tracks.fork (sl : Tracks G l a) (sr : Tracks G r b) (ok : (fork l r).Valid) :
    Tracks G (fork l r) (fork a b) := by
  refine ⟨by rw [verts,verts,sl.support,sr.support],?_⟩
  intro x hx
  by_cases h : x ∈ a.verts
  · obtain ⟨y,hy,c,e⟩ := sl.witness x h
    refine ⟨y,mem_union_left _ hy,?_,Cuts.forget G subset_union_left e⟩
    rw [color,color,ite_eq_left h,ite_eq_left hy,c]
  · obtain ⟨y,hy,c,e⟩ := sr.witness x ((mem_union.mp hx).resolve_left h)
    have out : y ∉ l.verts := fun m => ok.2.2 y m hy
    refine ⟨y,mem_union_right _ hy,?_,Cuts.forget G subset_union_right e⟩
    rw [color,color,ite_eq_right h,ite_eq_right out,c]

end HasseJump.Clique.Search.Exterior
