import HasseAffineLength

/-! Point queries inside an affine tile. Bisect on the number of
instructions *before* a row. A tie skips an empty row. Only one row
needs a horizontal search, even when the row lengths are unequal. -/
namespace HasseCounting.Stack.Replay.Batch

private def bisect (cost : ℕ → ℕ) (j lo hi : ℕ) : ℕ :=
  if lo+1 < hi then
    let m := (lo+hi)/2
    if j < cost m then bisect cost j lo m else bisect cost j m hi
  else lo
termination_by hi-lo
decreasing_by all_goals omega

private theorem bracket (cost : ℕ → ℕ) (j lo hi : ℕ)
    (lt : lo < hi) (left : cost lo ≤ j) (right : j < cost hi) :
    let i := bisect cost j lo hi
    i < hi ∧ cost i ≤ j ∧ j < cost (i+1) := by
  rw [bisect]
  by_cases more : lo+1 < hi
  · rw [ite_eq_left more]
    let m := (lo+hi)/2
    have a : lo < m := by omega
    have b : m < hi := by omega
    change (let i := if j < cost m then bisect cost j lo m else bisect cost j m hi
            i < hi ∧ cost i ≤ j ∧ j < cost (i+1))
    by_cases test : j < cost m
    · rw [ite_eq_left test]
      obtain ⟨before,bounds⟩ := bracket cost j lo m a left test
      exact ⟨before.trans b,bounds⟩
    · rw [ite_eq_right test]
      exact bracket cost j m hi b (not_lt.mp test) right
  · rw [ite_eq_right more]
    exact ⟨lt,left,by rwa [show lo+1 = hi by omega]⟩
termination_by hi-lo
decreasing_by all_goals omega

namespace Tile

def before (bs : Row) (i : ℕ) := (Tile.mk bs i).ticks

def rowIndex (t : Tile) (j : ℕ) := bisect (before t.runs) j 0 t.count

theorem rowIndex_bounds (t : Tile) (j : ℕ) (hit : j < t.ticks) :
    let i := t.rowIndex j
    i < t.count ∧ before t.runs i ≤ j ∧ j < before t.runs (i+1) := by
  obtain ⟨bs,n⟩ := t
  have pos : 0 < n := by
    cases n with
    | zero => exact (Nat.not_lt_zero j hit).elim
    | succ k => exact Nat.succ_pos k
  exact bracket (before bs) j 0 n pos (Nat.zero_le _) hit

def wordAt (t : Tile) (j : ℕ) : Option ℕ :=
  if j < t.ticks then
    let i := bisect (before t.runs) j 0 t.count
    Projection.lookup (t.runs.map fun b => (b.1.size i,b.2)) (j-before t.runs i)
  else none

private theorem row_at (bs : Row) (i j : ℕ) :
    Projection.lookup (bs.map fun b => (b.1.size i,b.2)) j = (Batch.expand i bs)[j]? := by
  rw [Projection.lookup_eq,Projection.decode,List.flatMap_map] <;> rfl

private theorem prefix_at (bs : Row) (n k j : ℕ) (lt : j < before bs n) :
    (Tile.mk bs (n+k)).expand[j]? = (Tile.mk bs n).expand[j]? := by
  have fits : j < (Tile.mk bs n).expand.length := by rw [Tile.length]; exact lt
  simp only [Tile.expand] at fits ⊢
  rw [List.range_add,List.flatMap_append,List.getElem?_append_left fits]

theorem wordAt_eq (t : Tile) (j : ℕ) : t.wordAt j = t.expand[j]? := by
  obtain ⟨bs,n⟩ := t
  rw [wordAt]
  by_cases hit : j < (Tile.mk bs n).ticks
  · rw [ite_eq_left hit]
    have pos : 0 < n := by
      cases n with
      | zero => exact (Nat.not_lt_zero j hit).elim
      | succ n => exact Nat.succ_pos n
    let i := bisect (before bs) j 0 n
    obtain ⟨lt,left,right⟩ := bracket (before bs) j 0 n pos (Nat.zero_le _) hit
    have pre := prefix_at bs (i+1) (n-(i+1)) j right
    rw [Nat.add_sub_of_le (show i+1 ≤ n from lt)] at pre
    have step : (Tile.mk bs (i+1)).expand =
        (Tile.mk bs i).expand ++ Batch.expand i bs := by
      simp only [Tile.expand]
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    have past : (Tile.mk bs i).expand.length ≤ j := by rw [Tile.length]; exact left
    rw [pre,step,List.getElem?_append_right past,Tile.length]
    exact row_at bs i (j-before bs i)
  · rw [ite_eq_right hit,List.getElem?_eq_none (by rw [Tile.length]; exact not_lt.mp hit)]

end Tile
end HasseCounting.Stack.Replay.Batch
