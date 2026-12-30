import MathProofs.HasseJump.ExpressionLength

/-! # Restricting the supports of a presentation

A guide tests supports, including the root and the leaves. Unary
instructions keep the same support. When a paint targets a vacant
colour, renaming the entire child preserves every test of the guide.
-/

namespace HasseJump.Clique.Search.Exterior
open Term Finset Slots.Syntax.Compiler

variable {V K J : Type} [DecidableEq V] {D E : Finset V → Prop}
  {t u : Term V K}

def Guided (D : Finset V → Prop) : Term V K → Prop
  | .empty _ => D ∅
  | .leaf x _ => D {x}
  | .fork a b => D (a.verts ∪ b.verts) ∧ Guided D a ∧ Guided D b
  | .paint _ _ a | .link _ _ a => Guided D a

theorem Guided.root (g : Guided D t) : D t.verts := by
  induction t with
  | empty _ | leaf _ _ => exact g
  | fork _ _ _ _ => exact g.1
  | paint _ _ _ ih | link _ _ _ ih => exact ih g

theorem Guided.mono (g : Guided D t) (sub : ∀ s, D s → E s) : Guided E t := by
  induction t with
  | empty _ | leaf _ _ => exact sub _ g
  | fork _ _ l r => exact ⟨sub _ g.1,l g.2.1,r g.2.2⟩
  | paint _ _ _ ih | link _ _ _ ih => exact ih g

theorem Guided.number (g : Guided D t) (c : K → J) :
    Guided D (Slots.Syntax.Compiler.number c t) := by
  induction t with
  | empty _ | leaf _ _ => exact g
  | fork _ _ l r =>
    rw [Slots.Syntax.Compiler.number,Guided,number_verts,number_verts]
    exact ⟨g.1,l g.2.1,r g.2.2⟩
  | paint _ _ _ ih | link _ _ _ ih => exact ih g

theorem guided_of_all (all : ∀ s, D s) (t : Term V K) : Guided D t := by
  induction t with
  | empty _ | leaf _ _ => exact all _
  | fork _ _ l r => exact ⟨all _,l,r⟩
  | paint _ _ _ ih | link _ _ _ ih => exact ih

variable [DecidableEq K] {d : Bool}

/-- The potential is measured on the original term, even when the
replacement omits a fork, a paint, or a redundant link. -/
structure Pruned (D : Finset V → Prop) (d : Bool) (t u : Term V K) : Prop where
  copy : Copy d t u
  guide : Guided D u
  size : u.nodes ≤ t.nodes
  charge : u.nodes + (paletteOf t).card + 1 ≤ 3 * t.verts.card + (pairsOf d t).card

omit [DecidableEq V] [DecidableEq K] in
private theorem number_size (c : K → K) (v : Term V K) :
    (number c v).nodes = v.nodes := by
  induction v <;> simp_all only [number,nodes]

theorem Pruned.paint (h : Pruned D d t u) (i j : K) :
    ∃ v, Pruned D d (Term.paint i j t) v := by
  have pal : paletteOf (Term.paint i j t) = (paletteOf t).image (recode i j) := by
    rw [paletteOf,paletteOf,image_image] <;> rfl
  have step := h.charge
  have len := h.size
  have e : pairsOf d (Term.paint i j t) = pairsOf d t := rfl
  by_cases drop : (paletteOf (Term.paint i j t)).card < (paletteOf t).card
  · refine ⟨_,h.copy.paint i j,h.guide,Nat.succ_le_succ len,?_⟩
    rw [nodes,verts,e]
    omega
  have eq := Nat.le_antisymm (show (paletteOf (Term.paint i j t)).card ≤ (paletteOf t).card by
    rw [pal]; exact card_image_le) (le_of_not_gt drop)
  have small : u.nodes + (paletteOf (Term.paint i j t)).card + 1 ≤
      3 * (Term.paint i j t).verts.card + (pairsOf d (Term.paint i j t)).card := by
    rw [eq,verts,e]
    exact step
  by_cases fixed : ∀ x ∈ t.verts, t.color x = recode i j (t.color x)
  · exact ⟨u,⟨⟨h.copy.support,fun x hx => (h.copy.colors x hx).trans (fixed x hx)⟩,
      h.copy.valid,h.copy.arcs⟩,h.guide,Nat.le_succ_of_le len,small⟩
  push Not at fixed
  obtain ⟨x,hx,hx'⟩ := fixed
  have xi : t.color x = i := by
    by_contra ne
    exact hx' (by simp [recode,ne])
  rw [xi,recode,if_pos rfl] at hx'
  let σ := Equiv.swap i j
  have fresh (z) (hz : z ∈ t.verts) : t.color z ≠ j := by
    intro zj
    apply drop
    apply card_lt_card
    constructor
    · intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      rw [color,recode]
      split
      · exact mem_image.mpr ⟨z,hz,zj⟩
      · exact mem_image_of_mem t.color ha
    · intro sub
      obtain ⟨a,_,e'⟩ := mem_image.mp (sub (show i ∈ paletteOf t from mem_image.mpr ⟨x,hx,xi⟩))
      by_cases ai : t.color a = i
      · exact hx' (by simpa [color,recode,ai] using e'.symm)
      · exact ai (by simpa [color,recode,ai] using e')
  have col (z) (hz : z ∈ t.verts) : σ (t.color z) = recode i j (t.color z) := by
    dsimp only [σ]
    by_cases zi : t.color z = i
    · rw [zi,recode,if_pos rfl,Equiv.swap_apply_left]
    · rw [recode,if_neg zi,Equiv.swap_apply_of_ne_of_ne zi (fresh z hz)]
  refine ⟨number σ u,⟨⟨(number_verts _ _).trans h.copy.support,?_⟩,
    number_valid σ.injective h.copy.valid,?_⟩,h.guide.number σ,?_,?_⟩
  · intro z hz
    exact (number_color σ.injective u z).trans
      ((congrArg σ (h.copy.colors z hz)).trans (col z hz))
  · intro x hx y hy
    exact (number_edge_iff σ.injective d u x y).trans (h.copy.arcs x hx y hy)
  · rw [number_size]
    exact Nat.le_succ_of_le len
  · rw [number_size]
    exact small

end HasseJump.Clique.Search.Exterior
