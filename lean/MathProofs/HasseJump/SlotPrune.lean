import MathProofs.HasseJump.ExtremaShadow

/-! # Removing repeated arc insertions from directed expressions

Keep the highest link supplying each arc. A paint can merge colours,
so a link is tested against the pullback of the future rectangles.
-/
namespace HasseJump.Clique.Slots.Syntax
open Extrema
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq K]

def clean : Term V K → Later K → Term V K
  | .empty i, _ => .empty i
  | .leaf x i, _ => .leaf x i
  | .fork l r, F => .fork (clean l F) (clean r F)
  | .paint i j t, F => .paint i j (clean t (pull F (Term.recode i j)))
  | .link i j t, F =>
    if F i j then clean t (shadow F i j) else .link i j (clean t (shadow F i j))

theorem clean_nodes (t : Term V K) (F : Later K) : (clean t F).nodes ≤ t.nodes := by
  induction t generalizing F with
  | empty i => exact le_rfl
  | leaf x i => exact le_rfl
  | fork l r il ir =>
    rw [clean,Term.nodes,Term.nodes]
    exact Nat.succ_le_succ (Nat.add_le_add (il F) (ir F))
  | paint i j t ih =>
    rw [clean,Term.nodes,Term.nodes]
    exact Nat.succ_le_succ (ih (pull F (Term.recode i j)))
  | link i j t ih =>
    rw [clean,Term.nodes]
    split
    · exact (ih (shadow F i j)).trans (Nat.le_succ _)
    · rw [Term.nodes]
      exact Nat.succ_le_succ (ih (shadow F i j))

variable [DecidableEq V]

/-- Every retained rectangle is disjoint from the arcs of its child. -/
def Irredundant : Term V K → Prop
  | .empty _ => True
  | .leaf _ _ => True
  | .fork l r => Irredundant l ∧ Irredundant r
  | .paint _ _ t => Irredundant t
  | .link i j t => Irredundant t ∧
      ∀ x ∈ t.verts, ∀ y ∈ t.verts, t.color x = i → t.color y = j → ¬ t.edge true x y

theorem clean_verts (t : Term V K) (F : Later K) : (clean t F).verts = t.verts := by
  induction t generalizing F with
  | empty i => rfl
  | leaf x i => rfl
  | fork l r il ir => rw [clean,Term.verts,il,ir,Term.verts]
  | paint i j t ih => rw [clean,Term.verts,ih,Term.verts]
  | link i j t ih => rw [clean]; split <;> exact ih (shadow F i j)

theorem clean_color (t : Term V K) (F : Later K) (x : V) :
    (clean t F).color x = t.color x := by
  induction t generalizing F with
  | empty i => rfl
  | leaf y i => rfl
  | fork l r il ir => rw [clean,Term.color,clean_verts,il,ir,Term.color]
  | paint i j t ih => rw [clean,Term.color,ih,Term.color]
  | link i j t ih => rw [clean]; split <;> exact ih (shadow F i j)

variable {t : Term V K}

theorem clean_valid (h : t.Valid) (F : Later K) : (clean t F).Valid := by
  induction t generalizing F with
  | empty i => exact h
  | leaf x i => exact h
  | fork l r il ir =>
    rw [clean]
    refine ⟨il h.1 F,ir h.2.1 F,?_⟩
    intro x hx hy
    rw [clean_verts] at hx hy
    exact h.2.2 x hx hy
  | paint i j t ih => rw [clean]; exact ih h (pull F (Term.recode i j))
  | link i j t ih =>
    rw [clean]
    split
    · exact ih h.1 (shadow F i j)
    · exact ⟨ih h.1 (shadow F i j),h.2⟩

/-- On the support, the cleaned subtree presents exactly the arcs still
active in the original subtree under the given future links. -/
theorem clean_spec (h : t.Valid) (F : Later K) :
    active (clean t F) (fun _ _ => False) = active t F ∧ Irredundant (clean t F) := by
  induction t generalizing F with
  | empty i =>
    rw [clean]
    refine ⟨?_,trivial⟩
    funext x y
    simp [active,Term.edge]
  | leaf x i =>
    rw [clean]
    refine ⟨?_,trivial⟩
    funext a b
    simp [active,Term.edge]
  | fork l r il ir =>
    obtain ⟨al,ql⟩ := il h.1 F
    obtain ⟨ar,qr⟩ := ir h.2.1 F
    have ok := clean_valid h F
    rw [clean] at ok ⊢
    refine ⟨?_,ql,qr⟩
    rw [active_fork ok,active_fork h,al,ar]
  | paint i j t ih =>
    rw [clean,active_paint,active_paint,Irredundant]
    exact ih h (pull F (Term.recode i j))
  | link i j t ih =>
    obtain ⟨a,q⟩ := ih h.1 (shadow F i j)
    rw [clean]
    by_cases hide : F i j
    · rw [ite_eq_left hide,shadow_skip t F hide]
      exact ⟨a,q⟩
    rw [ite_eq_right hide,Irredundant]
    refine ⟨?_,q,?_⟩
    · rw [shadow_fill t false F hide,← a]
      funext x y
      apply Bool.eq_iff_iff.mpr
      rw [active_iff,Term.verts,Term.edge,Term.rect,filled,active_iff,ink_group,
        ink_group,clean_verts,clean_color,clean_color]
      constructor
      · rintro ⟨hx,hy,e,_⟩
        rcases e with e | ⟨u,v⟩ | ⟨bad,_⟩
        · exact .inl ⟨hx,hy,e,fun f => f⟩
        · exact .inr ⟨⟨hx,u⟩,hy,v⟩
        · exact Bool.noConfusion bad
      · rintro (⟨hx,hy,e,_⟩ | ⟨⟨hx,u⟩,hy,v⟩)
        · exact ⟨hx,hy,.inl e,fun f => f⟩
        · exact ⟨hx,hy,.inr (.inl ⟨u,v⟩),fun f => f⟩
    · intro x hx y hy xi yj e
      have seen : active (clean t (shadow F i j)) (fun _ _ => False) x y = true :=
        active_iff.mpr ⟨hx,hy,e,fun f => f⟩
      rw [a] at seen
      rw [clean_color] at xi yj
      exact (active_iff.mp seen).2.2.2 (.inr ⟨xi,yj⟩)

theorem clean_correct {G : V → V → Prop} (h : t.Presents true G) :
    (clean t (fun _ _ => False)).Presents true G ∧ Irredundant (clean t (fun _ _ => False)) := by
  obtain ⟨a,q⟩ := clean_spec h.1 (fun _ _ => False)
  refine ⟨⟨clean_valid h.1 _,fun x => by rw [clean_verts]; exact h.2.1 x,?_⟩,q⟩
  intro x y
  have eq : active (clean t (fun _ _ => False)) (fun _ _ => False) x y = true ↔
      active t (fun _ _ => False) x y = true := by rw [a]
  simpa [active_iff,clean_verts,h.2.1,h.2.2] using eq

end
end HasseJump.Clique.Slots.Syntax
