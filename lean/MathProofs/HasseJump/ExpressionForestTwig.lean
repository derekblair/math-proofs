import MathProofs.HasseJump.ExpressionHasse

/-! # Attaching a leaf with three colours

All leaves start at colour one. Colour zero is retired permanently.
A new vertex can therefore join its parent inside the parent's leaf,
before any instruction of the surrounding expression sees it.
-/

namespace HasseJump.Clique.Search.Woods
open Term Finset

variable {V : Type}

abbrev Tree (V : Type) := Term V (Fin 3)

def Quiet : Tree V → Prop
  | .empty _ => True
  | .leaf _ i => i = 1
  | .fork l r => Quiet l ∧ Quiet r
  | .paint i _ t => Quiet t ∧ i ≠ 0
  | .link i j t => Quiet t ∧ i ≠ 0 ∧ j ≠ 0

def twig (u v : V) (b : Bool) : Tree V :=
  let t : Tree V := fork (leaf u 1) (paint 1 2 (leaf v 1))
  paint 2 0 (bif b then link 1 2 t else link 2 1 t)

variable [DecidableEq V]

def graft (u v : V) (b : Bool) : Tree V → Tree V
  | .empty i => .empty i
  | .leaf x i => if x = u then twig u v b else .leaf x i
  | .fork l r => .fork (graft u v b l) (graft u v b r)
  | .paint i j t => .paint i j (graft u v b t)
  | .link i j t => .link i j (graft u v b t)

variable {u v : V} {b : Bool} {t s : Tree V}

theorem unchanged (h : u ∉ t.verts) : graft u v b t = t := by
  induction t with
  | empty => rfl
  | leaf x i =>
    have ne : x ≠ u := fun e => h (mem_singleton.mpr e.symm)
    rw [graft,if_neg ne]
  | fork l r il ir =>
    rw [graft,il (fun m => h (mem_union_left _ m)),ir (fun m => h (mem_union_right _ m))]
  | paint _ _ _ ih => rw [graft,ih h]
  | link _ _ _ ih => rw [graft,ih h]

structure Sprout (u v : V) (b : Bool) (t s : Tree V) : Prop where
  valid : s.Valid
  quiet : Quiet s
  mem : ∀ x, x ∈ s.verts ↔ x = v ∨ x ∈ t.verts
  colors : ∀ x ∈ t.verts, s.color x = t.color x
  retired : s.color v = 0
  old : ∀ x ∈ t.verts, ∀ y ∈ t.verts, s.edge true x y ↔ t.edge true x y
  incident : ∀ x ∈ t.verts,
    (s.edge true x v ↔ x = u ∧ b = true) ∧ (s.edge true v x ↔ x = u ∧ b = false)
  loop : ¬ s.edge true v v
  size : s.nodes = t.nodes + 5

theorem twig_spec (ne : v ≠ u) (b : Bool) : Sprout u v b (.leaf u 1) (twig u v b) := by
  cases b <;>
    constructor <;>
    simp [twig,Valid,Quiet,verts,or_comm,color,recode,edge,rect,nodes,ne,Ne.symm ne] <;>
    decide

theorem Sprout.paint {i j : Fin 3} (h : Sprout u v b t s) (hi : i ≠ 0) :
    Sprout u v b (.paint i j t) (.paint i j s) := by
  refine ⟨h.valid,⟨h.quiet,hi⟩,h.mem,fun x hx => congrArg (recode i j) (h.colors x hx),
    ?_,h.old,h.incident,h.loop,?_⟩
  · rw [color,h.retired,recode,if_neg (Ne.symm hi)]
  · rw [nodes,nodes,h.size]
    omega

theorem Sprout.link {i j : Fin 3} (h : Sprout u v b t s)
    (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j) :
    Sprout u v b (.link i j t) (.link i j s) := by
  refine ⟨⟨h.valid,ne⟩,⟨h.quiet,hi,hj⟩,h.mem,h.colors,h.retired,?_,?_,?_,?_⟩
  · intro x hx y hy
    rw [edge,edge,h.old x hx y hy,h.colors x hx,h.colors y hy]
  · intro x hx
    simpa [edge,rect,h.retired,Ne.symm hi,Ne.symm hj] using h.incident x hx
  · simp [edge,h.loop,rect,h.retired,Ne.symm hi]
  · rw [nodes,nodes,h.size]
    omega

end HasseJump.Clique.Search.Woods
