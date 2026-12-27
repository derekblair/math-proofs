import MathProofs.HasseJump.CliqueTerm
import MathProofs.HasseJump.StrictPath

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
  exact StrictPath.path_iff all (t.edgeBit true) (fun i j => edgeBit_iff t true i j) x y

theorem strict {xs : List V} (all : ∀ x, x ∈ xs) (t : Term V K)
    (acyclic : ∀ x, ¬ TransGen (t.edge true) x x) :
    IsStrictOrder V (fun x y => path xs t x y = true) where
  irrefl x h := acyclic x ((path_iff all t x x).mp h)
  trans x y z h g := (path_iff all t x z).mpr
    (TransGen.trans ((path_iff all t x y).mp h) ((path_iff all t y z).mp g))

end HasseJump.Clique.Dag
