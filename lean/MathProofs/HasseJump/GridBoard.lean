import MathProofs.HasseJump.GridBlocks

/-! # From two choices per block to one word on the grid

The two forward incidences at a cell determine both values there.
Diagonal cells identify the column word with the row word.
-/

namespace HasseJump.Clique.Grid

variable {k : ℕ}

def index (a : Block k) (d : Bool) : Fin k :=
  ⟨coord k a d,by
    rcases cases_block a with ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩
    · rw [(row_coord i d).2]; exact i.isLt
    · cases d
      · rw [(cell_coord i j).2.1]; exact i.isLt
      · rw [(cell_coord i j).2.2]; exact j.isLt
    · rw [(col_coord i d).2]; exact i.isLt⟩

theorem row_index (i : Fin k) (d : Bool) : index (row i) d = i :=
  Fin.ext (row_coord i d).2

theorem col_index (i : Fin k) (d : Bool) : index (col i) d = i :=
  Fin.ext (col_coord i d).2

theorem cell_left (i j : Fin k) : index (cell i j) false = i :=
  Fin.ext (cell_coord i j).2.1

theorem cell_right (i j : Fin k) : index (cell i j) true = j :=
  Fin.ext (cell_coord i j).2.2

def forward (a b : Block k) : Prop :=
  stage k a + 1 = stage k b ∧ index a true = index b false

theorem forward_rank (k : ℕ) :
    ∃ f : Block k → ℕ, ∀ i j, forward i j → f i < f j :=
  ⟨fun a => stage k a,fun _ _ h => Nat.lt_of_succ_le h.1.le⟩

theorem incidences (i j : Fin k) : forward (row i) (cell i j) ∧ forward (cell i j) (col j) := by
  simp [forward,(row_coord i true).1,(col_coord j false).1,(cell_coord i j).1,
    row_index,col_index,cell_left,cell_right]

variable {X : Type} (P : Fin k → Fin k → X → X → Prop)

def test (a : Block k) := P (index a false) (index a true)

abbrev Board :=
  {p : (Block k → X) × (Block k → X) //
    (∀ i, test P i (p.1 i) (p.2 i)) ∧ ∀ i j, forward i j → p.1 j = p.2 i}

abbrev Line := {u : Fin k → X // ∀ i j, P i j (u i) (u j)}

def fill (u : Line P) : Board P :=
  ⟨(fun a => u.val (index a false),fun a => u.val (index a true)),
    fun _ => u.property _ _,fun _ _ h => congrArg u.val h.2.symm⟩

theorem cross (p : Board P) (i j : Fin k) : P i j (p.val.2 (row i)) (p.val.1 (col j)) := by
  have h := p.property.1 (cell i j)
  rw [test,cell_left,cell_right,p.property.2 _ _ (incidences i j).1,
    ← p.property.2 _ _ (incidences i j).2] at h
  exact h

variable (diag : ∀ i x y, P i i x y → x = y)

include diag in
theorem same (p : Board P) (i : Fin k) : p.val.2 (row i) = p.val.1 (col i) :=
  diag i _ _ (cross P p i i)

def readRows (p : Board P) (h : ∀ i x y, P i i x y → x = y) : Line P :=
  ⟨fun i => p.val.2 (row i),fun i j => by
    simpa only [← same P h p j] using cross P p i j⟩

def boardEquiv (h : ∀ i x y, P i i x y → x = y) : Line P ≃ Board P where
  toFun := fill P
  invFun p := readRows P p h
  left_inv u := Subtype.ext (funext fun i => congrArg u.val (row_index i true))
  right_inv p := by
    have both (a : Block k) : p.val.2 (row (index a false)) = p.val.1 a ∧
        p.val.2 (row (index a true)) = p.val.2 a := by
      have t := p.property.1 a
      unfold test at t
      rcases cases_block a with ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩
      · rw [row_index,row_index] at t ⊢
        exact ⟨(h i _ _ t).symm,rfl⟩
      · rw [cell_left,cell_right]
        exact ⟨(p.property.2 _ _ (incidences i j).1).symm,
          (same P h p j).trans (p.property.2 _ _ (incidences i j).2)⟩
      · rw [col_index,col_index] at t ⊢
        exact ⟨same P h p i,(same P h p i).trans (h i _ _ t)⟩
    exact Subtype.ext (Prod.ext (funext fun a => (both a).1) (funext fun a => (both a).2))

end HasseJump.Clique.Grid
