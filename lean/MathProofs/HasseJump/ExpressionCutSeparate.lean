import MathProofs.HasseJump.ExpressionCutPlan
import MathProofs.HasseJump.CliqueBatch

/-! # The palette cost of separating the operands at every union

Only the colours occupied at the union have to be disjoint. Temporary
colours inside either operand are free to overlap.
-/

namespace HasseJump.Clique.Search.Cuts
open Finset Term

variable {V K : Type} [DecidableEq V] [DecidableEq K]

def Apart (l r : Term V K) := ∀ x ∈ l.verts, ∀ y ∈ r.verts, l.color x ≠ r.color y

def Separated : Term V K → Prop
  | .empty _ | .leaf _ _ => True
  | .paint _ _ t | .link _ _ t => Separated t
  | .fork l r => Separated l ∧ Separated r ∧ Apart l r

theorem Separated.links {t : Term V K} (h : Separated t) (ps : List (K × K)) :
    Separated (Term.links ps t) := by
  induction ps with
  | nil => exact h
  | cons _ _ ih => exact ih

theorem Separated.paints {t : Term V K} (h : Separated t) (f : K → K) (ks : List K) :
    Separated (Term.paints f ks t) := by
  induction ks with
  | nil => exact h
  | cons _ _ ih =>
    rw [Term.paints]
    split <;> exact ih

variable [Fintype V] {G : V → V → Prop} [DecidableRel G] {b : ℕ}

theorem Apart.budget {l r : Term V (Fin b)} (h : Apart l r) (a : l.Twins G) (c : r.Twins G) :
    load G l.verts + load G r.verts ≤ b := by
  have dis : Disjoint (l.verts.image l.color) (r.verts.image r.color) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,e⟩ := mem_image.mp hj
    exact h x hx y hy e.symm
  refine (Nat.add_le_add (occupied a) (occupied c)).trans ?_
  rw [← card_union_of_disjoint dis]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem separate_plan {d : Bool} {t : Term V (Fin b)} (h : t.Context d G)
    (s : Separated t) : Plan G b b t.verts := by
  induction t with
  | empty i => exact .base (by simp [verts]) (twins_bound h.outside)
  | leaf x i => exact .base (by simp [verts]) (twins_bound h.outside)
  | paint i j t ih => exact ih h.paint s
  | link i j t ih => exact ih h.link s
  | fork l r il ir =>
    rw [Separated] at s
    have a := il h.left s.1
    have c := ir h.right s.2.1
    rw [verts]
    rcases eq_empty_or_nonempty l.verts with e | u
    · rw [e,empty_union]
      exact c
    rcases eq_empty_or_nonempty r.verts with e | v
    · rw [e,union_empty]
      exact a
    have fits := twins_bound h.outside
    rw [verts] at fits
    exact .split a c u v (disjoint_left.mpr fun x hx => h.valid.2.2 x hx) fits
      (s.2.2.budget h.left.outside h.right.outside)

end HasseJump.Clique.Search.Cuts
