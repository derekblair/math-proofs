import MathProofs.HasseJump.SlotSyntax
import MathProofs.HasseJump.SlotPrune

/-! # Changing the palette without naming the anonymous leaves

The same substitution gives natural numbers for the extrema keys
and bounded indices for the named expression given to the index walk.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler

variable {V K J : Type} {c : K → J}

def number (c : K → J) : Term V K → Term V J
  | .empty i => .empty (c i)
  | .leaf x i => .leaf x (c i)
  | .fork l r => .fork (number c l) (number c r)
  | .paint i j t => .paint (c i) (c j) (number c t)
  | .link i j t => .link (c i) (c j) (number c t)

theorem encode_number (name : V → ℕ) (code : J → ℕ) (c : K → J) (t : Term V K) :
    encode name code (number c t) = encode name (code ∘ c) t := by
  induction t <;> simp_all only [number,encode,Function.comp_apply]

theorem number_code (c : K → ℕ) (t : Term V K) :
    anonymous id (number c t) = anonymous c t := by
  unfold anonymous
  induction t <;> simp_all only [number,encode,id_eq]

variable [DecidableEq V]

theorem number_verts (c : K → J) (t : Term V K) : (number c t).verts = t.verts := by
  induction t <;> simp_all only [number,Term.verts]

variable [DecidableEq K] [DecidableEq J]

theorem number_color (inj : Function.Injective c) (t : Term V K) (x : V) :
    (number c t).color x = c (t.color x) := by
  induction t with
  | empty i => rfl
  | leaf y i => rfl
  | fork l r il ir =>
    rw [number,Term.color,number_verts,il,ir,Term.color]
    split <;> rfl
  | paint i j t ih =>
    rw [number,Term.color,ih,Term.color]
    simp only [Term.recode,inj.eq_iff]
    split <;> rfl
  | link i j t ih => exact ih

theorem number_edge (inj : Function.Injective c) (t : Term V K) (x y : V) :
    (number c t).edge true x y ↔ t.edge true x y := by
  induction t <;> simp_all only [number,Term.edge,number_verts,Term.rect,number_color inj,inj.eq_iff]

variable {t : Term V K}

omit [DecidableEq K] [DecidableEq J] in
theorem number_valid (inj : Function.Injective c) (h : t.Valid) : (number c t).Valid := by
  induction t with
  | empty i => trivial
  | leaf x i => trivial
  | fork l r il ir =>
    rw [number,Term.Valid,number_verts,number_verts]
    exact ⟨il h.1,ir h.2.1,h.2.2⟩
  | paint i j t ih => exact ih h
  | link i j t ih => exact ⟨ih h.1,inj.ne h.2⟩

theorem number_fresh (inj : Function.Injective c) (h : Irredundant t) :
    Irredundant (number c t) := by
  induction t with
  | empty i => trivial
  | leaf x i => trivial
  | fork l r il ir => exact ⟨il h.1,ir h.2⟩
  | paint i j t ih => exact ih h
  | link i j t ih =>
    refine ⟨ih h.1,?_⟩
    simp only [number_verts,number_color inj,inj.eq_iff,number_edge inj]
    exact h.2

theorem number_presents (inj : Function.Injective c) {G : V → V → Prop}
    (h : t.Presents true G) : (number c t).Presents true G :=
  ⟨number_valid inj h.1,fun x => by rw [number_verts]; exact h.2.1 x,
    fun x y => (number_edge inj t x y).trans (h.2.2 x y)⟩

end HasseJump.Clique.Slots.Syntax.Compiler
