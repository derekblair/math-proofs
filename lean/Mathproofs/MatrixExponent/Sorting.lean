import Mathlib

/-! The Batcher bitonic comparison schedule on 2^w wires.
This module proves the count recurrence; ordered execution and gate synthesis are separate. -/
namespace Mathproofs.MatrixExponent.Batcher

structure Comparator where
  left : ℕ
  right : ℕ
  ascending : Bool
  deriving DecidableEq, Repr

def Comparator.shift (d : ℕ) (c : Comparator) : Comparator :=
  ⟨c.left + d, c.right + d, c.ascending⟩

def merge : ℕ → Bool → List Comparator
  | 0, _ => []
  | w + 1, asc =>
    let h := 2 ^ w
    let q := merge w asc
    ((List.range h).map fun i => ⟨i, i + h, asc⟩) ++ q ++ q.map (Comparator.shift h)

def sort : ℕ → Bool → List Comparator
  | 0, _ => []
  | w + 1, asc =>
    sort w true ++ (sort w false).map (Comparator.shift (2 ^ w)) ++ merge (w + 1) asc

theorem merge_count (w : ℕ) (asc : Bool) : 2 * (merge w asc).length = 2 ^ w * w := by
  induction w with
  | zero => simp [merge]
  | succ w ih =>
    simp only [merge, List.length_append, List.length_map, List.length_range]
    calc
      2 * (2 ^ w + (merge w asc).length + (merge w asc).length) =
          2 * 2 ^ w + 2 * (2 * (merge w asc).length) := by omega
      _ = 2 ^ (w + 1) * (w + 1) := by rw [ih, pow_succ]; ring

theorem sort_count (w : ℕ) (asc : Bool) : 4 * (sort w asc).length = 2 ^ w * w * (w + 1) := by
  induction w generalizing asc with
  | zero => simp [sort]
  | succ w ih =>
    simp only [sort, List.length_append, List.length_map]
    calc
      4 * ((sort w true).length + (sort w false).length + (merge (w + 1) asc).length) =
          4 * (sort w true).length + 4 * (sort w false).length +
            2 * (2 * (merge (w + 1) asc).length) := by omega
      _ = 2 ^ (w + 1) * (w + 1) * (w + 1 + 1) := by
        rw [ih true, ih false, merge_count, pow_succ]; ring

example : (sort 4 true).length = 80 := by decide

#print axioms merge_count
#print axioms sort_count

end Mathproofs.MatrixExponent.Batcher
