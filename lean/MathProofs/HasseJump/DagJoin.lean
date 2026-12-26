import MathProofs.HasseJump.DagStable

/-! # Adding the induced cross covers before routing a union -/

namespace HasseJump.Clique.Dag
open HasseTreedepth Term Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K]

def side (w : Term V (Label K)) (x : V) := (w.color x).1

/-- Only the cross covers are missing. An occupied label determines
both contacts with the opposite child and the eventual parent label. -/
structure Split (lt : V → V → Prop) [DecidableRel lt] (t : Term V K)
    (w : Term V (Label K)) : Prop where
  valid : w.Valid
  support : w.verts = t.verts
  live : ∀ x ∈ t.verts, side w x ≠ none
  same : ∀ x ∈ t.verts, ∀ y ∈ t.verts, w.color x = w.color y → profile lt t x = profile lt t y
  internal : ∀ x ∈ t.verts, ∀ y ∈ t.verts,
    w.edge true x y ↔ Covers lt x y ∧ side w x = side w y
  copies : ∀ x ∈ t.verts, ∀ y ∈ t.verts, w.color x = w.color y →
    ∀ z, side w z ≠ side w x → (Covers lt x z ↔ Covers lt y z) ∧ (Covers lt z x ↔ Covers lt z y)

variable {lt : V → V → Prop} [DecidableRel lt] {D : V → V → Prop}
  {l r t : Term V K} {a b w : Term V (Label K)}

theorem split_fork [IsStrictOrder V lt] (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (ctx : (fork l r).Context true D) (ha : Compiled lt l false a) (hb : Compiled lt r true b) :
    Split lt (fork l r) (fork a b) := by
  have sep := ctx.valid.2.2
  have rev : ∀ x ∈ r.verts, x ∉ l.verts := fun x hx hl => sep x hl hx
  have ca : ∀ x ∈ l.verts, (fork a b).color x = (some false,profile lt l x) := by
    intro x hx
    rw [color,ha.support,ite_eq_left hx,ha.colors x hx]
  have cb : ∀ x ∈ r.verts, (fork a b).color x = (some true,profile lt r x) := by
    intro x hx
    rw [color,ha.support,ite_eq_right (rev x hx),hb.colors x hx]
  have ba : ∀ x ∈ l.verts, side (fork a b) x = some false := fun x h => congrArg Prod.fst (ca x h)
  have bb : ∀ x ∈ r.verts, side (fork a b) x = some true := fun x h => congrArg Prod.fst (cb x h)
  have mixed : ∀ x ∈ l.verts, ∀ y ∈ r.verts, (fork a b).color x ≠ (fork a b).color y := by
    intro x hx y hy
    rw [ca x hx,cb y hy]
    simp
  refine ⟨⟨ha.valid,hb.valid,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [ha.support,hb.support]
    exact sep
  · rw [verts,ha.support,hb.support,verts]
  · intro x hx
    rw [verts,mem_union] at hx
    rcases hx with h | h
    · rw [ba x h]
      exact Option.some_ne_none _
    · rw [bb x h]
      exact Option.some_ne_none _
  · intro x hx y hy e
    rw [verts,mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [ca x hx,ca y hy] at e
      exact stable (u := fork l r) (f := id) reach ctx.left.outside
        (fun _ h => mem_union_left _ h) (fun z h => by simp [color,h])
        hx hy (congrArg Prod.snd e)
    · exact (mixed x hx y hy e).elim
    · exact (mixed y hy x hx e.symm).elim
    · rw [cb x hx,cb y hy] at e
      exact stable (u := fork l r) (f := id) reach ctx.right.outside
        (fun _ h => mem_union_right _ h) (fun z h => by simp [color,rev z h])
        hx hy (congrArg Prod.snd e)
  · intro x hx y hy
    rw [edge,ha.support,hb.support]
    rw [verts,mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [ba x hx,ba y hy,ha.arcs x hx y hy]
      simp [hx,hy,sep x hx]
    · rw [ba x hx,bb y hy]
      simp [rev y hy,sep x hx]
    · rw [bb x hx,ba y hy]
      simp [rev x hx,sep y hy]
    · rw [bb x hx,bb y hy,hb.arcs x hx y hy]
      simp [hx,hy,rev x hx]
  · intro x hx y hy e z hz
    rw [verts,mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [ca x hx,ca y hy] at e
      have out : z ∉ l.verts := fun h => hz ((ba z h).trans (ba x hx).symm)
      exact (outside reach ctx.left.outside hx hy (congrArg Prod.snd e) out).2
    · exact (mixed x hx y hy e).elim
    · exact (mixed y hy x hx e.symm).elim
    · rw [cb x hx,cb y hy] at e
      have out : z ∉ r.verts := fun h => hz ((bb z h).trans (bb x hx).symm)
      exact (outside reach ctx.right.outside hx hy (congrArg Prod.snd e) out).2

def rectangles (xs : List V) (E : V → V → Prop) [DecidableRel E] (w : Term V (Label K)) :=
  let ks := used xs w
  (ks ×ˢ ks).filter fun p => decide
    (p.1.1 ≠ p.2.1 ∧ ∃ x ∈ w.verts, ∃ y ∈ w.verts, w.color x = p.1 ∧ w.color y = p.2 ∧ E x y)

variable {xs : List V}

theorem rectangles_ne {E : V → V → Prop} [DecidableRel E] (p : Label K × Label K)
    (hp : p ∈ rectangles xs E w) : p.1 ≠ p.2 := by
  have h := (of_decide_eq_true (List.mem_filter.mp hp).2).1
  exact fun e => h (congrArg Prod.fst e)

theorem rectangles_length [Fintype K] (xs : List V) (E : V → V → Prop)
    [DecidableRel E] (w : Term V (Label K)) :
    (rectangles xs E w).length ≤ min xs.length (Fintype.card (Label K)) *
      min xs.length (Fintype.card (Label K)) := by
  unfold rectangles
  apply (List.length_filter_le _ _).trans
  rw [List.length_product]
  exact Nat.mul_le_mul (used_length xs w) (used_length xs w)

variable [Fintype V]

theorem Split.cross (h : Split lt t w) (all : ∀ x, x ∈ xs)
    {x y : V} (hx : x ∈ t.verts) (hy : y ∈ t.verts) :
    (w.color x,w.color y) ∈ rectangles xs (Covers lt) w ↔
      side w x ≠ side w y ∧ Covers lt x y := by
  have mx : x ∈ w.verts := by rw [h.support]; exact hx
  have my : y ∈ w.verts := by rw [h.support]; exact hy
  simp only [rectangles,List.mem_filter,List.mem_product,mem_used all mx,mem_used all my,
    true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨ne,a,ha,b,hb,ea,eb,ab⟩
    rw [h.support] at ha hb
    have diff : side w x ≠ side w y := ne
    have ax : side w a = side w x := congrArg Prod.fst ea
    have by' : side w b = side w y := congrArg Prod.fst eb
    have ba : side w b ≠ side w a := by rw [ax,by']; exact Ne.symm diff
    have xb := (h.copies a ha x hx ea b ba).1.mp ab
    have xy : side w x ≠ side w b := by rw [by']; exact diff
    exact ⟨diff,(h.copies b hb y hy eb x xy).2.mp xb⟩
  · rintro ⟨ne,xy⟩
    exact ⟨ne,x,mx,y,my,rfl,rfl,xy⟩

theorem Split.join (h : Split lt t w) (all : ∀ x, x ∈ xs) :
    Pending lt t (links (rectangles xs (Covers lt) w) w) := by
  have add := links_spec (rectangles xs (Covers lt) w) (fun p hp => rectangles_ne p hp) w h.valid
  refine ⟨add.valid,add.support.trans h.support,?_,?_,?_⟩
  · intro x hx
    rw [add.colors]
    exact h.live x hx
  · intro x hx y hy e
    rw [add.colors,add.colors] at e
    exact h.same x hx y hy e
  · intro x hx y hy
    rw [add.arcs,h.internal x hx y hy,h.cross all hx hy]
    by_cases eq : side w x = side w y <;> simp [eq]

end HasseJump.Clique.Dag
