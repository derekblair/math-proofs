import MathProofs.HasseJump.ExpressionKey
import MathProofs.HasseJump.ExpressionSwap

/-! # Replacement in a shortest expression

Only edges and colours on the support matter. Minimality with respect
to these data passes to each child, including both operands of a fork.
-/

namespace HasseJump.Clique.Search
open Term Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K] {d : Bool}
  {l r t u a b : Term V K} {i j : K}

structure Copy (d : Bool) (t u : Term V K) : Prop extends Same t u where
  valid : u.Valid
  arcs : ∀ x ∈ t.verts, ∀ y ∈ t.verts, u.edge d x y ↔ t.edge d x y

theorem Copy.refl (ok : t.Valid) : Copy d t t :=
  ⟨⟨rfl,fun _ _ => rfl⟩,ok,fun _ _ _ _ => Iff.rfl⟩

theorem Copy.paint (h : Copy d t u) (i j : K) : Copy d (.paint i j t) (.paint i j u) :=
  ⟨h.toSame.paint i j,h.valid,h.arcs⟩

theorem Copy.link (h : Copy d t u) (ne : i ≠ j) : Copy d (.link i j t) (.link i j u) := by
  refine ⟨h.toSame.link i j,⟨h.valid,ne⟩,?_⟩
  intro x hx y hy
  rw [edge,edge,h.arcs x hx y hy,h.colors x hx,h.colors y hy]

theorem Copy.fork (hl : Copy d l a) (hr : Copy d r b)
    (sep : ∀ x ∈ l.verts, x ∉ r.verts) : Copy d (.fork l r) (.fork a b) := by
  refine ⟨hl.toSame.fork hr.toSame,⟨hl.valid,hr.valid,?_⟩,?_⟩
  · rw [hl.support,hr.support]
    exact sep
  intro x _ y _
  rw [edge,edge,hl.support,hr.support]
  constructor
  · rintro (⟨hx,hy,e⟩ | ⟨hx,hy,e⟩)
    · exact Or.inl ⟨hx,hy,(hl.arcs x hx y hy).mp e⟩
    · exact Or.inr ⟨hx,hy,(hr.arcs x hx y hy).mp e⟩
  · rintro (⟨hx,hy,e⟩ | ⟨hx,hy,e⟩)
    · exact Or.inl ⟨hx,hy,(hl.arcs x hx y hy).mpr e⟩
    · exact Or.inr ⟨hx,hy,(hr.arcs x hx y hy).mpr e⟩

def Shortest (d : Bool) (t : Term V K) :=
  ∀ u, Copy d t u → t.nodes ≤ u.nodes

theorem shortest_exists (d : Bool) (ok : t.Valid) :
    ∃ u, Copy d t u ∧ Shortest d u := by
  classical
  have ex : ∃ n : ℕ, ∃ u, Copy d t u ∧ u.nodes = n := ⟨_,t,Copy.refl ok,rfl⟩
  obtain ⟨u,h,len⟩ := Nat.find_spec ex
  refine ⟨u,h,fun a ha => ?_⟩
  rw [len]
  refine Nat.find_min' ex ⟨a,?_,rfl⟩
  refine ⟨⟨ha.support.trans h.support,?_⟩,ha.valid,?_⟩
  · intro x hx
    exact (ha.colors x (by rw [h.support]; exact hx)).trans (h.colors x hx)
  · intro x hx y hy
    exact (ha.arcs x (by rw [h.support]; exact hx) y (by rw [h.support]; exact hy)).trans
      (h.arcs x hx y hy)

theorem Shortest.children (ok : (fork l r).Valid) (h : Shortest d (fork l r)) :
    Shortest d l ∧ Shortest d r := by
  constructor
  · intro u hu
    have e := h _ (hu.fork (Copy.refl ok.2.1) ok.2.2)
    simp only [nodes] at e
    omega
  · intro u hu
    have e := h _ ((Copy.refl ok.1).fork hu ok.2.2)
    simp only [nodes] at e
    omega

theorem Shortest.nonempty (ok : (fork l r).Valid) (h : Shortest d (fork l r)) :
    l.verts.Nonempty ∧ r.verts.Nonempty := by
  constructor
  · by_contra no
    have e := not_nonempty_iff_eq_empty.mp no
    have c : Copy d (fork l r) r := by
      refine ⟨⟨by simp [verts,e],?_⟩,ok.2.1,?_⟩
      · simp [color,e]
      · intro x hx y hy
        simp only [verts,e,empty_union] at hx hy
        simp [edge,e,hx,hy]
    have len := h _ c
    rw [nodes] at len
    omega
  · by_contra no
    have e := not_nonempty_iff_eq_empty.mp no
    have c : Copy d (fork l r) l := by
      refine ⟨⟨by simp [verts,e],?_⟩,ok.1,?_⟩
      · intro x hx
        simp only [verts,e,union_empty] at hx
        simp [color,hx]
      · intro x hx y hy
        simp only [verts,e,union_empty] at hx hy
        simp [edge,e,hx,hy]
    have len := h _ c
    rw [nodes] at len
    omega

/-- Recolouring into a vacant name could be done for free by a global
permutation inside the child. The source must also be occupied. -/
theorem Shortest.merges (ok : t.Valid) (h : Shortest d (paint i j t)) :
    i ≠ j ∧ (∃ x ∈ t.verts, t.color x = i) ∧ ∃ y ∈ t.verts, t.color y = j := by
  have changeSome : ∃ x ∈ t.verts, t.color x ≠ recode i j (t.color x) := by
    by_contra! no
    have len := h t ⟨⟨rfl,no⟩,ok,fun _ _ _ _ => Iff.rfl⟩
    rw [nodes] at len
    omega
  obtain ⟨x,hx,diff⟩ := changeSome
  have eq : t.color x = i := by
    by_contra ne
    exact diff (by simp [recode,ne])
  rw [eq,recode,if_pos rfl] at diff
  refine ⟨diff,⟨x,hx,eq⟩,?_⟩
  by_contra! fresh
  obtain ⟨u,v,s,c,a,len⟩ := swap_paint d ok i j fresh
  have bad := h u ⟨⟨s,c⟩,v,fun x _ y _ => a x y⟩
  rw [nodes,len] at bad
  omega

end HasseJump.Clique.Search
