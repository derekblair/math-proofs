import MathProofs.HasseJump.CliqueTerm
import MathProofs.HasseJump.Refinement

/-! # Nonempty directed paths in an expression

Flood backwards from the destination, allowing a walk to wait at a vertex.
Require an actual first arc into the flooded set. This keeps a nonempty
closed walk visible on the diagonal, even before acyclicity is assumed.
-/

namespace HasseJump.Clique.Dag
open Term Relation

variable {V K : Type} [DecidableEq V] [DecidableEq K]

def path (xs : List V) (t : Term V K) (x y : V) : Bool :=
  (Refinement.flood (fun a b => decide (a = b) || t.edgeBit true a b) xs y).any
    (t.edgeBit true x)

theorem path_iff {xs : List V} (all : ∀ x, x ∈ xs) (t : Term V K) (x y : V) :
    path xs t x y = true ↔ TransGen (t.edge true) x y := by
  let p := fun a b => decide (a = b) || t.edgeBit true a b
  have step (a b : V) : p a b = true ↔ a = b ∨ t.edge true a b := by
    simp only [p,Bool.or_eq_true,decide_eq_true_eq,edgeBit_iff]
  rw [path,List.any_eq_true]
  change (∃ z ∈ Refinement.flood p xs y, t.edgeBit true x z = true) ↔ _
  simp only [Refinement.flood_iff p xs all (by simp [p]),edgeBit_iff]
  constructor
  · rintro ⟨z,suffix,first⟩
    induction suffix with
    | refl => exact .single first
    | tail _ e ih =>
      rcases (step _ _).mp e with rfl | arc
      · exact ih
      · exact ih.tail arc
  · intro walk
    induction walk with
    | single e => exact ⟨_,.refl,e⟩
    | tail _ e ih =>
      obtain ⟨z,suffix,first⟩ := ih
      exact ⟨z,suffix.tail ((step _ _).mpr (.inr e)),first⟩

theorem strict {xs : List V} (all : ∀ x, x ∈ xs) (t : Term V K)
    (acyclic : ∀ x, ¬ TransGen (t.edge true) x x) :
    IsStrictOrder V (fun x y => path xs t x y = true) where
  irrefl x h := acyclic x ((path_iff all t x x).mp h)
  trans x y z h g := (path_iff all t x z).mpr
    (TransGen.trans ((path_iff all t x y).mp h) ((path_iff all t y z).mp g))

end HasseJump.Clique.Dag
