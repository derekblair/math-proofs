import MathProofs.HasseJump.ExpressionCoreShortHints
import MathProofs.HasseJump.ExpressionCoreRankDegree

/-! # The square grid with a path at its origin

Coordinates are independent of the numbering of the input order.
The path may be empty. Only its first vertex can touch the grid.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid

def Adj {m : ℕ} (x y : Fin m × Fin m) : Prop :=
  (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
  (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val))

def cells {m : ℕ} {V : Type} [DecidableEq V] (f : Fin m × Fin m → V) :=
  Finset.univ.image f

def Tail {m n : ℕ} : ((Fin m × Fin m) ⊕ Fin n) → ((Fin m × Fin m) ⊕ Fin n) → Prop
  | .inl x, .inl y => Adj x y
  | .inl x, .inr i | .inr i, .inl x => x.1.val = 0 ∧ x.2.val = 0 ∧ i.val = 0
  | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val

end HasseJump.Clique.Search.Cores.Traces.Grid
