import MathProofs.HasseJump.ExpressionReplace

/-! # Completing a partial expression by future joins

The final graph on a child can depend on links applied above a fork,
including links between colours that were already present on that child.
The same future matrix is needed on both sides.
-/

namespace HasseJump.Clique.Search
open Term Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K]
  {l r t u a b : Term V K} {i j : K} {d : Bool} {G : V → V → Prop} {f : Future K}

structure Fits (d : Bool) (G : V → V → Prop) (f : Future K) (t : Term V K) : Prop where
  valid : t.Valid
  arcs : ∀ x ∈ t.verts, ∀ y ∈ t.verts,
    G x y ↔ t.edge d x y ∨ f (t.color x,t.color y) = true

theorem Fits.copy (h : Fits d G f t) (c : Copy d t u) : Fits d G f u := by
  refine ⟨c.valid,?_⟩
  rw [c.support]
  intro x hx y hy
  rw [c.arcs x hx y hy,c.colors x hx,c.colors y hy]
  exact h.arcs x hx y hy

def pull (i j : K) (f : Future K) : Future K :=
  fun p => f (recode i j p.1,recode i j p.2)

def add (d : Bool) (i j : K) (f : Future K) : Future K :=
  fun p => decide ((p.1 = i ∧ p.2 = j) ∨ (d = false ∧ p.1 = j ∧ p.2 = i)) || f p

theorem fits_paint : Fits d G f (paint i j t) ↔ Fits d G (pull i j f) t :=
  ⟨fun h => ⟨h.valid,h.arcs⟩,fun h => ⟨h.valid,h.arcs⟩⟩

theorem fits_link : Fits d G f (link i j t) ↔ Fits d G (add d i j f) t ∧ i ≠ j := by
  have eq (x y : V) :
      ((link i j t).edge d x y ∨ f ((link i j t).color x,(link i j t).color y) = true) ↔
        t.edge d x y ∨ add d i j f (t.color x,t.color y) = true := by
    simp only [edge,rect,color,add,Bool.or_eq_true,decide_eq_true_eq,or_assoc]
  constructor
  · intro h
    exact ⟨⟨h.valid.1,fun x hx y hy => (h.arcs x hx y hy).trans (eq x y)⟩,h.valid.2⟩
  · rintro ⟨h,ne⟩
    exact ⟨⟨h.valid,ne⟩,fun x hx y hy => (h.arcs x hx y hy).trans (eq x y).symm⟩

theorem Fits.left (h : Fits d G f (fork l r)) : Fits d G f l := by
  refine ⟨h.valid.1,?_⟩
  intro x hx y hy
  have eq := h.arcs x (mem_union_left _ hx) y (mem_union_left _ hy)
  simpa [edge,color,hx,hy,h.valid.2.2 x hx] using eq

theorem Fits.right (h : Fits d G f (fork l r)) : Fits d G f r := by
  refine ⟨h.valid.2.1,?_⟩
  intro x hx y hy
  have nx : x ∉ l.verts := fun m => h.valid.2.2 x m hx
  have ny : y ∉ l.verts := fun m => h.valid.2.2 y m hy
  have eq := h.arcs x (mem_union_right _ hx) y (mem_union_right _ hy)
  simpa [edge,color,hx,hy,nx,ny] using eq

/-- Replacement can change internal edges already paid for by future
joins. Cross edges depend only on colours. -/
theorem Fits.replace (h : Fits d G f (fork l r)) (hl : Same l a) (hr : Same r b)
    (left : Fits d G f a) (right : Fits d G f b) : Fits d G f (fork a b) := by
  have sep : ∀ x ∈ a.verts, x ∉ b.verts := by
    rw [hl.support,hr.support]
    exact h.valid.2.2
  refine ⟨⟨left.valid,right.valid,sep⟩,?_⟩
  intro x hx y hy
  have z := hl.fork hr
  have ox : x ∈ (fork l r).verts := z.support ▸ hx
  have oy : y ∈ (fork l r).verts := z.support ▸ hy
  by_cases p : x ∈ a.verts ∧ y ∈ a.verts
  · simpa [edge,color,p.1,p.2,sep x p.1] using left.arcs x p.1 y p.2
  by_cases q : x ∈ b.verts ∧ y ∈ b.verts
  · have nx : x ∉ a.verts := fun m => sep x m q.1
    have ny : y ∉ a.verts := fun m => sep y m q.2
    simpa [edge,color,q.1,q.2,nx,ny] using right.arcs x q.1 y q.2
  rw [h.arcs x ox y oy,z.colors x ox,z.colors y oy]
  have absent {c e : Term V K} (lc : ¬ (x ∈ c.verts ∧ y ∈ c.verts))
      (re : ¬ (x ∈ e.verts ∧ y ∈ e.verts)) : ¬ (fork c e).edge d x y := by
    rintro (⟨m,n,_⟩ | ⟨m,n,_⟩)
    · exact lc ⟨m,n⟩
    · exact re ⟨m,n⟩
  have after := absent p q
  rw [hl.support] at p
  rw [hr.support] at q
  rw [or_iff_right (absent p q),or_iff_right after]

end HasseJump.Clique.Search
