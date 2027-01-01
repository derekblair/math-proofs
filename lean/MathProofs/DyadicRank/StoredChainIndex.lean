import MathProofs.DyadicRank.WalkFormula

/-! Allocate one row label per internal node of the collision recursion.
Branch zero drops the head and branch i+1 merges it into tail role i.
No testing of formula equality is needed. -/
namespace DyadicRank.StoredChain
open Tape Tape.Formula
variable {I V : Type} {j : ℕ}

def boxes : ℕ → ℕ
  | 0 => 0
  | j+1 => (j+1)*boxes j + 1

def root (j : ℕ) : Fin (boxes (j+1)) := ⟨0,Nat.succ_pos _⟩

def child (b : Fin (j+1)) (t : Fin (boxes j)) : Fin (boxes (j+1)) :=
  (finProdFinEquiv (b,t)).succ

abbrev Inputs (V I : Type) (j : ℕ) := Fin j → V → Formula I

def branch (w : Inputs V I (j+1)) : Fin (j+1) → Inputs V I j :=
  Fin.cons (fun k => w k.succ) (combine w)

def rows : (j : ℕ) → Inputs V I j → Fin (boxes j) → V → Formula I
  | 0, _ => Fin.elim0
  | j+1, w =>
    Fin.cons (w 0) (fun t =>
      let u : Fin (j+1) × Fin (boxes j) := finProdFinEquiv.symm t
      rows j (branch w u.1) u.2)

theorem rows_root (w : Inputs V I (j+1)) : rows (j+1) w (root j) = w 0 := by
  change rows (j+1) w (0 : Fin ((j+1)*boxes j+1)) = _
  rw [rows]
  rfl

theorem rows_child (w : Inputs V I (j+1)) (b : Fin (j+1)) (t : Fin (boxes j)) :
    rows (j+1) w (child b t) = rows j (branch w b) t := by
  rw [rows]
  change rows j (branch w (finProdFinEquiv.symm (finProdFinEquiv (b,t))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (b,t))).2 = _
  rw [Equiv.symm_apply_apply]

end DyadicRank.StoredChain
