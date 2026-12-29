import MathProofs.DyadicRank.StoredNetGridIndex
import MathProofs.DyadicRank.StoredNetSquare

/-! Copy a pair of square inputs for each inner block and output
block. A missing coordinate on either axis emits a literal zero. -/
noncomputable section
namespace DyadicRank.StoredNet
open TileGrid (count)
open Tape (Formula)
open StoredBuild (Small leaf_small addAll addAll_small)
variable {I A B : Type} {d z e : ℕ}

abbrev GridInput (d z e : ℕ) := (Fin d × Fin z) ⊕ (Fin z × Fin e)
abbrev GridBatch (d z e : ℕ) := Fin (count z d) × Fin (count e d)
abbrev GridCell (d z e : ℕ) := Cell (GridBatch d z e) (Nat.clog 4 d)

def gridPair (f : A × B → I) : Option A → Option B → Formula I
  | some i, some j => .leaf (f (i,j))
  | _, _ => .lit 0

theorem gridPair_small (f : A × B → I) (x : Option A) (y : Option B) :
    Small 2 (gridPair f x y) := by
  cases x <;> cases y
  · exact ⟨Or.inl rfl,Nat.le_succ 1⟩
  · exact ⟨Or.inl rfl,Nat.le_succ 1⟩
  · exact ⟨Or.inl rfl,Nat.le_succ 1⟩
  · exact leaf_small _

def gridRow (d : ℕ) (i : Fin (4^Nat.clog 4 d)) : Option (Fin d) :=
  if h : i.val < d then some ⟨i.val,h⟩ else none

theorem gridRow_lift (i : Fin d) : gridRow d (gridLift i) = some i := by
  rewrite [gridRow,dite_eq_left (show (gridLift i).val < d from i.isLt)]
  rfl

def gridPorts (d z e : ℕ) : GridCell d z e ⊕ GridCell d z e → Formula (GridInput d z e)
  | .inl ((a,_),i,k) => gridPair Sum.inl (gridRow d i) (gridFind d z (a,k))
  | .inr ((a,b),k,j) => gridPair Sum.inr (gridFind d z (a,k)) (gridFind d e (b,j))

theorem gridPorts_small (x : GridCell d z e ⊕ GridCell d z e) : Small 2 (gridPorts d z e x) := by
  rcases x with ⟨⟨a,b⟩,i,k⟩ | ⟨⟨a,b⟩,k,j⟩ <;> exact gridPair_small _ _ _

def gridSum (hd : 0 < d) (z e : ℕ) (x : Fin d × Fin e) : Formula (GridCell d z e) :=
  addAll fun a : Fin (count z d) =>
    .leaf ((a,(gridLoc hd x.2).1),gridLift x.1,(gridLoc hd x.2).2)

theorem gridSum_small (hd : 0 < d) (z e : ℕ) (x : Fin d × Fin e) :
    Small (1+count z d*3) (gridSum hd z e x) :=
  addAll_small _ fun _ => leaf_small _

end DyadicRank.StoredNet
