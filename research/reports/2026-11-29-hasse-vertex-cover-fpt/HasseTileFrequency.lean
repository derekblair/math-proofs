import HasseTileSelect

/-! Count one word between two cuts without iterating over the intervening
rows. Search for each cut using all bands. Only then discard other words.
An empty row contributes nothing even when the cut lies on a boundary. -/
namespace HasseCounting.Stack.Replay.Batch.Tile
set_option maxHeartbeats 1000000

def rowHits (z i : ℕ) : Row → ℕ → ℕ
  | [],_ => 0
  | b :: bs,j =>
    let n := b.1.size i
    (if b.2 = z then min j n else 0) + rowHits z i bs (j-n)

private theorem block (z w n : ℕ) :
    ((List.replicate n w).filter (· == z)).length = if w = z then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.filter_cons]
    by_cases h : w = z <;> simp [h,ih]

theorem rowHits_eq (z i : ℕ) (bs : Row) (j : ℕ) :
    rowHits z i bs j = (((Batch.expand i bs).take j).filter (· == z)).length := by
  induction bs generalizing j with
  | nil => simp [rowHits,Batch.expand]
  | cons b bs ih =>
    change _ = (((List.replicate (b.1.size i) b.2 ++ Batch.expand i bs).take j).filter
      (· == z)).length
    rw [List.take_append,List.take_replicate,List.length_replicate,List.filter_append,
      List.length_append,block,rowHits,ih]

def rankBefore (t : Tile) (z j : ℕ) : ℕ :=
  if j < t.ticks then
    let i := t.rowIndex j
    ((Tile.mk t.runs i).kept z).ticks + rowHits z i t.runs (j-before t.runs i)
  else (t.kept z).ticks

private theorem whole (t : Tile) (z : ℕ) :
    (t.expand.filter (· == z)).length = (t.kept z).ticks := by
  rw [Tally.select_tile,Tile.length] <;> rfl

private theorem take_rows (bs : Row) (n k j : ℕ) (le : j ≤ before bs n) :
    (Tile.mk bs (n+k)).expand.take j = (Tile.mk bs n).expand.take j := by
  have fits : j ≤ (Tile.mk bs n).expand.length := by rw [Tile.length]; exact le
  simp only [Tile.expand] at fits ⊢
  rw [List.range_add,List.flatMap_append,List.take_append_of_le_length fits]

theorem rankBefore_eq (t : Tile) (z j : ℕ) :
    t.rankBefore z j = ((t.expand.take j).filter (· == z)).length := by
  obtain ⟨bs,n⟩ := t
  rw [rankBefore]
  by_cases hit : j < (Tile.mk bs n).ticks
  · rw [ite_eq_left hit]
    let i := (Tile.mk bs n).rowIndex j
    obtain ⟨lt,left,right⟩ := (Tile.mk bs n).rowIndex_bounds j hit
    have pre := take_rows bs (i+1) (n-(i+1)) j right.le
    rw [Nat.add_sub_of_le (show i+1 ≤ n from lt)] at pre
    have step : (Tile.mk bs (i+1)).expand =
        (Tile.mk bs i).expand ++ Batch.expand i bs := by
      simp only [Tile.expand]
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    have past : (Tile.mk bs i).expand.length ≤ j := by rw [Tile.length]; exact left
    change ((Tile.mk bs i).kept z).ticks + rowHits z i bs (j-before bs i) = _
    rw [pre,step,List.take_append,List.take_of_length_le past,List.filter_append,
      List.length_append,whole,Tile.length,rowHits_eq] <;> rfl
  · have past : (Tile.mk bs n).expand.length ≤ j := by rw [Tile.length]; exact not_lt.mp hit
    rw [ite_eq_right hit,List.take_of_length_le past,whole]

def countBetween (t : Tile) (z a b : ℕ) := t.rankBefore z b - t.rankBefore z a

theorem countBetween_eq (t : Tile) (z a b : ℕ) (le : a ≤ b) :
    t.countBetween z a b = (((t.expand.drop a).take (b-a)).filter (· == z)).length := by
  have cut : t.expand.take b = t.expand.take a ++ (t.expand.drop a).take (b-a) :=
    (congrArg (fun k => t.expand.take k) (Nat.add_sub_of_le le).symm).trans List.take_add
  rw [countBetween,rankBefore_eq,rankBefore_eq,cut,List.filter_append,List.length_append,
    Nat.add_sub_cancel_left]

end HasseCounting.Stack.Replay.Batch.Tile
