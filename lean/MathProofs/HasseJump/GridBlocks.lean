import MathProofs.HasseTreedepth.Problems

/-! # Row markers, cells and column markers

Number the blocks in three consecutive runs. Each block has two grid
coordinates. Following a forward arc equates the second coordinate of
the first block with the first coordinate of the next.
-/

namespace HasseJump.Clique.Grid

variable {k n : ℕ}

def pack (a : Fin k) (b : Fin n) : Fin (k*n) :=
  ⟨b.val + n * a.val,by
    have h := Nat.mul_le_mul_left n a.isLt
    rw [Nat.mul_succ,Nat.mul_comm n k] at h
    omega⟩

theorem unpack (a : Fin k) (b : Fin n) :
    (pack a b).val / n = a.val ∧ (pack a b).val % n = b.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt b.isLt
  simp [pack,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt b.isLt,Nat.mod_eq_of_lt b.isLt]

def blocks (k : ℕ) := k + k*k + k
abbrev Block (k : ℕ) := Fin (blocks k)

def row (i : Fin k) : Block k := ⟨i.val,by unfold blocks; omega⟩

def cell (i j : Fin k) : Block k :=
  ⟨k + (pack i j).val,by unfold blocks; have := (pack i j).isLt; omega⟩

def col (j : Fin k) : Block k := ⟨k + k*k + j.val,by unfold blocks; omega⟩

theorem cases_block (a : Block k) :
    (∃ i, a = row i) ∨ (∃ i j, a = cell i j) ∨ ∃ j, a = col j := by
  have ha := a.isLt
  unfold blocks at ha
  by_cases l : a.val < k
  · exact .inl ⟨⟨a.val,l⟩,Fin.ext rfl⟩
  by_cases m : a.val < k + k*k
  · have hk : 0 < k := Nat.pos_of_ne_zero (by intro e; subst k; simp at ha)
    have t : a.val - k < k*k := by omega
    refine .inr (.inl ⟨⟨_,(Nat.div_lt_iff_lt_mul hk).mpr t⟩,
      ⟨_,Nat.mod_lt (a.val-k) hk⟩,Fin.ext ?_⟩)
    change a.val = k + ((a.val-k) % k + k * ((a.val-k) / k))
    rw [Nat.mod_add_div,Nat.add_sub_of_le (not_lt.mp l)]
  · refine .inr (.inr ⟨⟨a.val - (k + k*k),by omega⟩,Fin.ext ?_⟩)
    exact (Nat.add_sub_of_le (not_lt.mp m)).symm

def stage (k a : ℕ) := bif decide (a < k) then 0 else
  bif decide (a < k + k*k) then 1 else 2

def coord (k a : ℕ) (second : Bool) :=
  bif decide (a < k) then a else
  bif decide (a < k + k*k) then (bif second then (a-k) % k else (a-k) / k)
  else a - (k + k*k)

theorem row_coord (i : Fin k) (d : Bool) :
    stage k (row i) = 0 ∧ coord k (row i) d = i.val := by
  simp [row,stage,coord,i.isLt]

theorem col_coord (i : Fin k) (d : Bool) :
    stage k (col i) = 2 ∧ coord k (col i) d = i.val := by
  have a : ¬ (col i).val < k := by change ¬ k + k*k + i.val < _; omega
  have b : ¬ (col i).val < k+k*k := by change ¬ k + k*k + i.val < _; omega
  simp only [stage,coord,decide_eq_false a,decide_eq_false b,Bool.cond_false]
  exact ⟨rfl,Nat.add_sub_cancel_left _ _⟩

theorem cell_coord (i j : Fin k) :
    stage k (cell i j) = 1 ∧ coord k (cell i j) false = i.val ∧
      coord k (cell i j) true = j.val := by
  have a : ¬ (cell i j).val < k := not_lt.mpr (Nat.le_add_right _ _)
  have b : (cell i j).val < k+k*k := Nat.add_lt_add_left (pack i j).isLt _
  simp only [stage,coord,decide_eq_false a,decide_eq_true b,Bool.cond_false,Bool.cond_true]
  change 1 = 1 ∧ (k + (pack i j).val - k) / k = _ ∧ (k + (pack i j).val - k) % k = _
  rw [Nat.add_sub_cancel_left]
  exact ⟨rfl,unpack i j⟩

end HasseJump.Clique.Grid
