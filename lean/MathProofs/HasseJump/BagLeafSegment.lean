import MathProofs.HasseJump.BagLeafCompare
import MathProofs.HasseJump.BagProfileReduce

/-! # Constant-mask groups in a leaf target

The last load carries the children. All preceding positions have an empty
right child. The grid order on nonempty words acts on every row of this
group, including its hidden witnesses, independently of the two subtrees.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide Profile

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A C : Area n}
  {s t a b : Target n} {w z : List ℕ}

def segment (C : Area n) (s t : Target n) : List ℕ → Target n
  | [] => .fork C 0 s t
  | [x] => .fork C x s t
  | x :: y :: xs => .fork C x (segment C s t (y :: xs)) (.tip ∅ 0)

theorem below_empty (h : Below w z) : w = [] ↔ z = [] := by
  cases h <;> simp

theorem segment_le (l : Raises s a) (r : Raises t b) (h : Below w z) (ne : w ≠ []) :
    Raises (segment C s t w) (segment C a b z) := by
  induction h with
  | nil => exact (ne rfl).elim
  | @step x y xs ys le e ih =>
    cases xs with
    | nil =>
      have eq := (below_empty e).mp rfl
      subst ys
      exact .fork le l r
    | cons i rest =>
      cases ys with
      | nil => cases (below_empty e).mpr rfl
      | cons => exact .fork le (ih (by simp)) (.tip le_rfl)
  | @left x y xs ys le e ih =>
    cases xs with
    | nil => cases (below_empty e).mp rfl
    | cons =>
      cases ys <;> exact .left le (ih (by simp))
  | @right x y xs ys le e ih =>
    cases ys with
    | nil => cases (below_empty e).mpr rfl
    | cons =>
      cases xs <;> exact .right le (ih (by simp))

theorem segment_reduce (ne : w ≠ []) :
    Raises (segment C s t w) (segment C s t (reduce w)) ∧
    Raises (segment C s t (reduce w)) (segment C s t w) := by
  obtain ⟨⟨l,r⟩,_⟩ := reduce_spec w
  exact ⟨segment_le (.refl _) (.refl _) l ne,
    segment_le (.refl _) (.refl _) r (mt (below_empty r).mp ne)⟩

theorem segment_rows (sym : ∀ x y, G x y = G y x) (ne : w ≠ []) :
    targetRows G U A k (segment C s t (reduce w)) = targetRows G U A k (segment C s t w) :=
  Subset.antisymm ((segment_reduce ne).2.rows sym) ((segment_reduce ne).1.rows sym)

end HasseJump.Frontier.Detour.Leaf
