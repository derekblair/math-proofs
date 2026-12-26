import MathProofs.HasseJump.CliqueBatch
import MathProofs.HasseJump.CliqueFork

/-! # Completing a Hasse join

Scan ordered pairs of colours in opposite palettes. A single actual arc
enables a rectangle. After the joins, clear obsolete bits within each
palette before moving both palettes to the requested side.
-/

namespace HasseJump.Clique
open Term

variable {V K : Type}

def lowerBit (p : Hue K → Bool) (q : Hue K) : Hue K := (q.1,q.2.1,q.2.2 && p q)

theorem lower_idem (p : Hue K → Bool) (q : Hue K) :
    lowerBit p (lowerBit p q) = lowerBit p q := by
  rcases q with ⟨i,s,b⟩
  cases b with
  | false => rfl
  | true => cases e : p (i,s,true) <;> simp [lowerBit,e]

def move (s : Bool) (q : Hue K) : Hue K := (q.1,s,q.2.2)

variable [DecidableEq V] [DecidableEq K] [Fintype V]
  (D : V → V → Prop) [DecidableRel D]

def crossPairs (ks : List (Hue K)) (w : Term V (Hue K)) :=
  (ks ×ˢ ks).filter fun p => decide
    (p.1.2.1 ≠ p.2.2.1 ∧ ∃ x y, x ∈ w.verts ∧ y ∈ w.verts ∧
      w.color x = p.1 ∧ w.color y = p.2 ∧ D x y)

variable {D} {t : Term V K} {w : Term V (Hue K)} {ks : List (Hue K)}

theorem cross_ne (p : Hue K × Hue K) (hp : p ∈ crossPairs D ks w) : p.1 ≠ p.2 := by
  have h := (of_decide_eq_true (List.mem_filter.mp hp).2).1
  exact fun e => h (congrArg (fun q : Hue K => q.2.1) e)

variable (D)

def remains (w : Term V (Hue K)) (i : Hue K) :=
  decide (∃ x ∈ w.verts, w.color x = i ∧ sends D w.verts x = true)

def finish (ks : List (Hue K)) (s : Bool) (w : Term V (Hue K)) :=
  paints (move s) ks (paints (lowerBit (remains D w)) ks (links (crossPairs D ks w) w))

variable {D}

theorem Ready.cross (h : Ready D t w) (all : ∀ a, a ∈ ks)
    {x y : V} (hx : x ∈ w.verts) (hy : y ∈ w.verts) :
    (w.color x,w.color y) ∈ crossPairs D ks w ↔ bank w x ≠ bank w y ∧ D x y := by
  simp only [crossPairs,List.mem_filter,List.mem_product,all,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨ne,a,b,ha,hb,ea,eb,ab⟩
    have diff : bank w x ≠ bank w y := ne
    have ax : bank w a = bank w x := congrArg (fun q : Hue K => q.2.1) ea
    have by' : bank w b = bank w y := congrArg (fun q : Hue K => q.2.1) eb
    have ba : bank w b ≠ bank w a := by rw [ax,by']; exact Ne.symm diff
    have xb := (h.copies a ha x hx ea b (Or.inr ba)).1.mp ab
    have xy : bank w x ≠ bank w b := by rw [by']; exact diff
    exact ⟨diff,(h.copies b hb y hy eb x (Or.inr xy)).2.mp xb⟩
  · rintro ⟨ne,xy⟩
    exact ⟨ne,x,y,hx,hy,rfl,rfl,xy⟩

theorem Ready.bit (h : Ready D t w) {x : V} (hx : x ∈ w.verts) :
    ((w.color x).2.2 && remains D w (w.color x)) = sends D w.verts x := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,remains,decide_eq_true_eq]
  constructor
  · rintro ⟨_,y,hy,e,yes⟩
    obtain ⟨z,hz,yz⟩ := sends_iff.mp yes
    exact sends_iff.mpr ⟨z,hz,(h.copies y hy x hx e z (Or.inl hz)).1.mp yz⟩
  · intro yes
    obtain ⟨z,hz,xz⟩ := sends_iff.mp yes
    exact ⟨h.live x hx z hz xz,x,hx,rfl,yes⟩

theorem Ready.finish (h : Ready D t w) (all : ∀ a, a ∈ ks) (s : Bool) :
    Tracks D t s (finish D ks s w) := by
  have add := links_spec (crossPairs D ks w) (fun p hp => cross_ne p hp) w h.valid
  have lower := paints_spec _ (lower_idem (remains D w)) ks all _ add.valid
  have shift := paints_spec (move s) (fun _ => rfl) ks all _ lower.valid
  refine ⟨shift.valid,shift.support.trans (lower.support.trans
    (add.support.trans h.support)),?_,?_⟩
  · intro x hx
    rw [← h.support] at hx
    unfold HasseJump.Clique.finish
    rw [shift.colors,lower.colors,add.colors,move,lowerBit]
    change ((w.color x).1,s,(w.color x).2.2 && remains D w (w.color x)) = _
    rw [h.base x hx,h.bit hx,h.support]
  · intro x hx y hy
    rw [← h.support] at hx hy
    unfold HasseJump.Clique.finish
    rw [shift.arcs,lower.arcs,add.arcs,h.internal x hx y hy,h.cross all hx hy]
    by_cases eq : bank w x = bank w y <;> simp [eq]

theorem finish_nodes (D : V → V → Prop) [DecidableRel D]
    (ks : List (Hue K)) (s : Bool) (w : Term V (Hue K)) :
    (finish D ks s w).nodes ≤ w.nodes + ks.length * ks.length + 2 * ks.length := by
  have lim : (crossPairs D ks w).length ≤ ks.length * ks.length := by
    unfold crossPairs
    apply (List.length_filter_le _ _).trans
    rw [List.length_product]
  unfold finish
  apply (nodes_paints (move s) ks (paints (lowerBit (remains D w)) ks
    (links (crossPairs D ks w) w))).trans
  apply (Nat.add_le_add_right (nodes_paints (lowerBit (remains D w)) ks
    (links (crossPairs D ks w) w)) ks.length).trans
  rw [nodes_links]
  omega

end HasseJump.Clique
