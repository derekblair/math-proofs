import MathProofs.HasseJump.ExpressionForestTwig

/-! # Preserving every old arc when inserting a new vertex -/

namespace HasseJump.Clique.Search.Woods
open Term Finset

variable {V : Type} [DecidableEq V] {u v : V} {b : Bool} {t s r : Tree V}

private theorem Sprout.internal (h : Sprout u v b t s) (x y : V) (a : x ≠ v) (c : y ≠ v) :
    (x ∈ s.verts ∧ y ∈ s.verts ∧ s.edge true x y) ↔
    (x ∈ t.verts ∧ y ∈ t.verts ∧ t.edge true x y) := by
  rw [h.mem,h.mem,or_iff_right a,or_iff_right c]
  exact and_congr_right fun hx => and_congr_right fun hy => h.old x hx y hy

private theorem Sprout.contacts (h : Sprout u v b t s) (parent : u ∈ t.verts)
    (x : V) (ne : x ≠ v) :
    ((x ∈ s.verts ∧ v ∈ s.verts ∧ s.edge true x v) ↔ x = u ∧ b = true) ∧
    ((v ∈ s.verts ∧ x ∈ s.verts ∧ s.edge true v x) ↔ x = u ∧ b = false) := by
  have hv := (h.mem v).mpr (.inl rfl)
  by_cases hx : x ∈ t.verts
  · have m := (h.mem x).mpr (.inr hx)
    simpa only [m,hv,true_and] using h.incident x hx
  · have diff : x ≠ u := fun e => hx (e.symm ▸ parent)
    simp [h.mem,ne,hx,diff]

theorem Sprout.left (h : Sprout u v b t s) (parent : u ∈ t.verts)
    (fresh : v ∉ (fork t r).verts) (ok : (fork t r).Valid) (q : Quiet r) :
    Sprout u v b (fork t r) (fork s r) := by
  have vr : v ∉ r.verts := fun m => fresh (mem_union_right _ m)
  have ne (x) (hx : x ∈ (fork t r).verts) : x ≠ v := fun e => fresh (e ▸ hx)
  refine ⟨⟨h.valid,ok.2.1,?_⟩,⟨h.quiet,q⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases (h.mem x).mp hx with rfl | a
    · exact vr
    · exact ok.2.2 x a
  · intro x
    rw [verts,verts,mem_union,mem_union,h.mem,or_assoc]
  · intro x hx
    rw [color,color]
    by_cases m : x ∈ t.verts
    · rw [if_pos ((h.mem x).mpr (.inr m)),if_pos m,h.colors x m]
    · have out : x ∉ s.verts := fun a => ((h.mem x).mp a).elim (ne x hx) m
      rw [if_neg out,if_neg m]
  · rw [color,if_pos ((h.mem v).mpr (.inl rfl)),h.retired]
  · intro x hx y hy
    rw [edge,edge,h.internal x y (ne x hx) (ne y hy)]
  · intro x hx
    simpa only [edge,vr,false_and,and_false,or_false] using h.contacts parent x (ne x hx)
  · simp [edge,h.loop,vr]
  · rw [nodes,nodes,h.size]
    omega

theorem Sprout.right (h : Sprout u v b t s) (parent : u ∈ t.verts)
    (fresh : v ∉ (fork r t).verts) (ok : (fork r t).Valid) (q : Quiet r) :
    Sprout u v b (fork r t) (fork r s) := by
  have vr : v ∉ r.verts := fun m => fresh (mem_union_left _ m)
  have ne (x) (hx : x ∈ (fork r t).verts) : x ≠ v := fun e => fresh (e ▸ hx)
  refine ⟨⟨ok.1,h.valid,?_⟩,⟨q,h.quiet⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx m
    rcases (h.mem x).mp m with rfl | a
    · exact vr hx
    · exact ok.2.2 x hx a
  · intro x
    rw [verts,verts,mem_union,mem_union,h.mem,or_left_comm]
  · intro x hx
    rw [color,color]
    split
    · rfl
    · exact h.colors x ((mem_union.mp hx).resolve_left (by assumption))
  · rw [color,if_neg vr,h.retired]
  · intro x hx y hy
    rw [edge,edge,h.internal x y (ne x hx) (ne y hy)]
  · intro x hx
    simpa only [edge,vr,false_and,and_false,false_or] using h.contacts parent x (ne x hx)
  · simp [edge,h.loop,vr]
  · rw [nodes,nodes,h.size]
    omega

theorem graft_spec (ok : t.Valid) (q : Quiet t) (parent : u ∈ t.verts)
    (fresh : v ∉ t.verts) (b : Bool) : Sprout u v b t (graft u v b t) := by
  induction t with
  | empty => exact (notMem_empty u parent).elim
  | leaf x i =>
    obtain rfl : u = x := mem_singleton.mp parent
    obtain rfl : i = 1 := q
    rw [graft,if_pos rfl]
    exact twig_spec (fun e => fresh (mem_singleton.mpr e)) b
  | fork l r il ir =>
    rw [graft]
    rcases mem_union.mp parent with a | c
    · rw [unchanged (ok.2.2 u a)]
      exact (il ok.1 q.1 a (fun m => fresh (mem_union_left _ m))).left a fresh ok q.2
    · have no : u ∉ l.verts := fun m => ok.2.2 u m c
      rw [unchanged no]
      exact (ir ok.2.1 q.2 c (fun m => fresh (mem_union_right _ m))).right c fresh ok q.1
  | paint _ _ _ ih => exact (ih ok q.1 parent fresh).paint q.2
  | link _ _ _ ih => exact (ih ok.1 q.1 parent fresh).link q.2.1 q.2.2 ok.2

end HasseJump.Clique.Search.Woods
