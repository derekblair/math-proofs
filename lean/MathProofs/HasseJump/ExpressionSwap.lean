import MathProofs.HasseJump.SlotColours

/-! # Painting into an unused colour

Swap two names throughout the child expression. The final colours on its
support agree with the paint, even if both names were used inside the child.
-/

namespace HasseJump.Clique.Search
open Slots.Syntax.Compiler

variable {V K : Type}

private theorem permute_nodes (e : Equiv.Perm K) (t : Term V K) :
    (number e t).nodes = t.nodes := by
  induction t <;> simp_all only [number,Term.nodes]

variable [DecidableEq V] [DecidableEq K]

theorem number_edge_iff {J : Type} [DecidableEq J] {c : K → J} (inj : Function.Injective c)
    (d : Bool) (t : Term V K) (x y : V) :
    (number c t).edge d x y ↔ t.edge d x y := by
  induction t <;> simp_all only [number,Term.edge,number_verts,Term.rect,
    number_color inj,inj.eq_iff]

theorem swap_paint {t : Term V K} (d : Bool) (ok : t.Valid) (i j : K)
    (fresh : ∀ x ∈ t.verts, t.color x ≠ j) :
    ∃ u : Term V K, u.Valid ∧ u.verts = t.verts ∧
      (∀ x ∈ t.verts, u.color x = Term.recode i j (t.color x)) ∧
      (∀ x y, u.edge d x y ↔ t.edge d x y) ∧ u.nodes = t.nodes := by
  refine ⟨number (Equiv.swap i j) t,number_valid (Equiv.swap i j).injective ok,
    number_verts _ _,?_,number_edge_iff (Equiv.swap i j).injective d t,
    permute_nodes (Equiv.swap i j) t⟩
  intro x hx
  rw [number_color (Equiv.swap i j).injective,Term.recode]
  by_cases h : t.color x = i
  · rw [if_pos h,h,Equiv.swap_apply_left]
  · rw [if_neg h,Equiv.swap_apply_of_ne_of_ne h (fresh x hx)]

end HasseJump.Clique.Search
